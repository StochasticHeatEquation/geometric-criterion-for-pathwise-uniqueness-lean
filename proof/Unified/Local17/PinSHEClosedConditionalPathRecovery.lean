/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/PathRecovery.lean. -/
module
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.Cadlag

open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace G17Closed.Conditional
noncomputable section

/-!
# Path recovery at the level of test functions

Conditional steps of `path-recovery-proof.tex`, 18fb9f052e99a61acfba9a4222d2652071663594.
Use nonnegative path times and positive real Lebesgue time as in Unified.Paths.
-/

private lemma hit_right {p : ℝ≥0 → Prop}
    (h : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), p s.toNNReal) (t : ℝ≥0) :
    ∃ᶠ r in 𝓝[>] t, p r := by
  intro hn
  obtain ⟨d, hd, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  obtain ⟨s, hs, hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (show (t : ℝ) < d from hd))).ne'
    (ae_restrict_of_ae_restrict_of_subset (fun _ hr => lt_of_le_of_lt t.2 hr.1) h)
  have hr : s.toNNReal ∈ Ioo t d := by
    change (t : ℝ) < (s.toNNReal : ℝ) ∧ (s.toNNReal : ℝ) < (d : ℝ)
    rwa [Real.coe_toNNReal s (t.2.trans hs.1.le)]
  exact hsub hr hp

/-- Closed constraints on a right-continuous family persist at every time,
including zero. This applies to linear relations, positivity and norm bounds. -/
public theorem right_closed_of_ae {E : Type*} [TopologicalSpace E] {f : ℝ≥0 → E}
    (hf : IsRightContinuous f) {S : Set E} (hS : IsClosed S)
    (h : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), f s.toNNReal ∈ S) (t : ℝ≥0) :
    f t ∈ S :=
  hS.mem_of_frequently_of_tendsto (hit_right (p := fun r => f r ∈ S) h t) (hf t)

/-- The same constraints hold at all strictly positive left limits. -/
public theorem left_closed_of_ae {E : Type*} [TopologicalSpace E] {f : ℝ≥0 → E}
    (hf : IsCadlag f) {S : Set E} (hS : IsClosed S)
    (h : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), f s.toNNReal ∈ S) {t : ℝ≥0} (ht : 0 < t) :
    f.leftLim t ∈ S := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  exact hS.mem_of_tendsto (hf.tendsto_nhdsLT_leftLim t)
    (.of_forall (right_closed_of_ae hf.isRightContinuous hS h))

private lemma drift_right {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    IsRightContinuous (fun t : ℝ≥0 => ∫ s in Ioc (0 : ℝ) t, f s.toNNReal) := by
  intro t
  let b := t + 1
  have htb : t < b := by unfold b; exact lt_add_one _
  obtain ⟨M, hM⟩ := (isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc (a := 0) (b := b))).exists_norm_le
  have hI : IntegrableOn (fun s : ℝ => f s.toNNReal) (Icc 0 (b : ℝ)) volume := by
    refine Measure.integrableOn_of_bounded (M := M) (by finiteness)
      (hf.isRightContinuous.measurable.comp measurable_real_toNNReal).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hM _ ⟨s.toNNReal, ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩, rfl⟩
  refine (intervalIntegral.continuousOn_primitive hI _ ⟨t.2, htb.le⟩).tendsto.comp ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousWithinAt, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT htb] with s hs using ⟨s.2, hs.2.le⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For one additional test f, take g = f'' and N the original noise pairing.
The identification with the density is needed only in product measure.
Right continuity of the drift follows from the recovered path itself. -/
public theorem recovered_weak_test_ae (P : Measure Ω) (μ : FiniteMeasure ℝ)
    (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (v : ℝ≥0 → Ω → ℝ → ℝ≥0)
    (f g : ℝ →ᵇ ℝ) (N : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hN : ∀ᵐ ω ∂P, IsRightContinuous (fun t => N t ω))
    (hv : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))), Measurable (v p.2.toNNReal p.1))
    (hD : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      (X p.2.toNNReal p.1 : Measure ℝ) =
        volume.withDensity (fun y => (v p.2.toNNReal p.1 y : ℝ≥0∞)))
    (hY : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ y, (v t.toNNReal ω y : ℝ) * f y) =
        (∫ y, f y ∂μ) + 1/2 * (∫ s in Ioc 0 t, ∫ y, (v s.toNNReal ω y : ℝ) * g y) +
        N t.toNNReal ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (∫ y, f y ∂(X t ω)) =
      (∫ y, f y ∂μ) + 1/2 * (∫ s in Ioc (0 : ℝ) t, ∫ y, g y ∂(X s.toNNReal ω)) + N t ω := by
  filter_upwards [hX, hN, Measure.ae_ae_of_ae_prod hv, Measure.ae_ae_of_ae_prod hD,
    hY] with ω hx hn hvm hd hy
  have pair (k : ℝ →ᵇ ℝ) : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ y, k y ∂(X s.toNNReal ω)) = ∫ y, (v s.toNNReal ω y : ℝ) * k y := by
    filter_upwards [hd, hvm] with s hs hm
    rw [hs, integral_withDensity_eq_integral_smul hm]
    rfl
  have drift (u : ℝ) : (∫ s in Ioc 0 u, ∫ y, g y ∂(X s.toNNReal ω)) =
      ∫ s in Ioc 0 u, ∫ y, (v s.toNNReal ω y : ℝ) * g y :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (pair g))
  let L (t : ℝ≥0) := ∫ y, f y ∂(X t ω)
  let R (t : ℝ≥0) := (∫ y, f y ∂μ) +
    1/2 * (∫ s in Ioc (0 : ℝ) t, ∫ y, g y ∂(X s.toNNReal ω)) + N t ω
  have hL : IsRightContinuous L := hx.isRightContinuous.continuous_comp
    (FiniteMeasure.continuous_integral f)
  have hR : IsRightContinuous R := (IsRightContinuous.const.add
    (IsRightContinuous.const.mul (drift_right (hx.continuous_comp
      (FiniteMeasure.continuous_integral g))))).add hn
  have he : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), L s.toNNReal = R s.toNNReal := by
    filter_upwards [pair f, hy, ae_restrict_mem measurableSet_Ioi] with s hs he hs'
    unfold L R
    rw [hs, Real.coe_toNNReal s (mem_Ioi.mp hs').le, drift]
    exact he
  intro t
  exact right_closed_of_ae (f := fun r => (L r, R r))
    (fun r => (hL r).prodMk_nhds (hR r)) (isClosed_eq continuous_fst continuous_snd) he t

/-- Product-measure formulation for the assumed test identity. -/
public theorem recovered_weak_test (P : Measure Ω) (μ : FiniteMeasure ℝ)
    (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (v : ℝ≥0 → Ω → ℝ → ℝ≥0)
    (f g : ℝ →ᵇ ℝ) (N : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hN : ∀ᵐ ω ∂P, IsRightContinuous (fun t => N t ω))
    (hv : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))), Measurable (v p.2.toNNReal p.1))
    (hD : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      (X p.2.toNNReal p.1 : Measure ℝ) =
        volume.withDensity (fun y => (v p.2.toNNReal p.1 y : ℝ≥0∞)))
    (hY : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      (∫ y, (v p.2.toNNReal p.1 y : ℝ) * f y) =
        (∫ y, f y ∂μ) + 1/2 * (∫ s in Ioc 0 p.2, ∫ y, (v s.toNNReal p.1 y : ℝ) * g y) +
        N p.2.toNNReal p.1) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (∫ y, f y ∂(X t ω)) =
      (∫ y, f y ∂μ) + 1/2 * (∫ s in Ioc (0 : ℝ) t, ∫ y, g y ∂(X s.toNNReal ω)) + N t ω := by
  exact recovered_weak_test_ae P μ X v f g N hX hN hv hD (Measure.ae_ae_of_ae_prod hY)

/-- A jump detected by one continuous real observable is isolated on the
left in the preimage of some basic open set. -/
private lemma observable_jumps {E : Type*} [TopologicalSpace E] {X : ℝ≥0 → E}
    (hX : IsCadlag X) {F : E → ℝ} (hF : Continuous F) :
    {t | F (X.leftLim t) ≠ F (X t)}.Countable := by
  let D (U : Set ℝ) := {r | F (X r) ∈ U}
  let J (U : Set ℝ) := {t | t ∈ D U ∧ 𝓝[D U ∩ Iio t] t = ⊥}
  have hJ : (⋃ U ∈ countableBasis ℝ, J U).Countable :=
    (countable_countableBasis ℝ).biUnion fun _ _ => countable_setOfPred_isolated_left_within
  refine hJ.mono ?_
  intro t ht
  obtain ⟨U, V, hU, hV, hu, hv, hd⟩ := t2_separation
    (show F (X.leftLim t) ≠ F (X t) from ht)
  obtain ⟨W, hw, hw', hwv⟩ := (isBasis_countableBasis ℝ).mem_nhds_iff.mp (hV.mem_nhds hv)
  refine mem_iUnion₂.mpr ⟨W, hw, hw', empty_mem_iff_bot.mp ?_⟩
  have he : ∀ᶠ r in 𝓝[<] t, F (X r) ∈ U :=
    ((hF.tendsto _).comp (hX.tendsto_nhdsLT_leftLim t)).eventually (hU.mem_nhds hu)
  have h' := he.filter_mono (nhdsWithin_mono t (inter_subset_right (s := D W)))
  exact mem_of_superset (inter_mem self_mem_nhdsWithin h') fun r hr =>
    disjoint_left.mp hd hr.2 (hwv hr.1.1)

/-- Countable determining tests (for instance, the dense tests and mass
from the construction) suffice for the jump argument. -/
public theorem countable_measure_jumps {ι : Type*} [Countable ι] (f : ι → ℝ →ᵇ ℝ)
    (sep : ∀ ν ξ : FiniteMeasure ℝ, (∀ i, (∫ y, f i y ∂ν) = ∫ y, f i y ∂ξ) → ν = ξ)
    {X : ℝ≥0 → FiniteMeasure ℝ} (hX : IsCadlag X) :
    {t | X.leftLim t ≠ X t}.Countable := by
  refine (countable_iUnion (fun i =>
    observable_jumps hX (FiniteMeasure.continuous_integral (f i)))).mono ?_
  intro t ht
  by_contra hh
  exact ht (sep _ _ fun i => by_contra fun h => hh (mem_iUnion.mpr ⟨i, h⟩))

/-- The left-limit density in product measure, with the equality event
measurable in the joint variables. -/
public theorem recovered_left_density {ι : Type*} [Countable ι] (f : ι → ℝ →ᵇ ℝ)
    (sep : ∀ ν ξ : FiniteMeasure ℝ, (∀ i, (∫ y, f i y ∂ν) = ∫ y, f i y ∂ξ) → ν = ξ)
    (P : Measure Ω) (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (v : ℝ≥0 → Ω → ℝ → ℝ≥0)
    (hX : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hD : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      (X p.2.toNNReal p.1 : Measure ℝ) =
        volume.withDensity (fun y => (v p.2.toNNReal p.1 y : ℝ≥0∞)))
    (hm : MeasurableSet {p : Ω × ℝ |
      Function.leftLim (fun t => X t p.1) p.2.toNNReal ≠ X p.2.toNNReal p.1}) :
    ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      FiniteMeasure.toMeasure (Function.leftLim (fun t => X t p.1) p.2.toNNReal) =
        volume.withDensity (fun y => (v p.2.toNNReal p.1 y : ℝ≥0∞)) := by
  have hj : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      Function.leftLim (fun t => X t p.1) p.2.toNNReal = X p.2.toNNReal p.1 := by
    rw [Measure.ae_prod_iff_ae_ae (by simpa [Set.compl_ofPred] using hm.compl)]
    filter_upwards [hX] with ω hx
    have hc := (countable_measure_jumps f sep hx).image NNReal.toReal
    filter_upwards [ae_restrict_of_ae (hc.ae_notMem volume), ae_restrict_mem measurableSet_Ioi]
      with s hs hpos
    exact by_contra fun hn => hs ⟨s.toNNReal, hn, Real.coe_toNNReal _ (mem_Ioi.mp hpos).le⟩
  filter_upwards [hj, hD] with p hp he
  rw [hp, he]

/-- Deterministic conclusion of recovered-total-mass along a locally uniformly
converging subsequence. The candidate left measures need not yet be known to be
weak left limits. Only the individual cutoff coordinates have left limits. -/
public theorem recovered_mass_of_cutoffs (χ : ℕ → ℝ →ᵇ ℝ)
    (hχ : ∀ n y, ‖χ n y‖ ≤ 1) (hone : ∀ y, Tendsto (fun n => χ n y) atTop (𝓝 1))
    (X L : ℝ≥0 → FiniteMeasure ℝ) (Y : ℕ → ℝ≥0 → ℝ) (M : ℝ≥0 → ℝ)
    (hY : ∀ n, IsCadlag (Y n)) (hM : IsCadlag M)
    (hrep : ∀ n t, Y n t = ∫ y, χ n y ∂(X t))
    (hleft : ∀ n t, 0 < t → (Y n).leftLim t = ∫ y, χ n y ∂(L t))
    (hu : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ t ≤ T, dist (Y n t) (M t) < ε) :
    (∀ t, (X t : Measure ℝ).real univ = M t) ∧
    ∀ t, 0 < t → (L t : Measure ℝ).real univ = M.leftLim t := by
  have lim (ν : FiniteMeasure ℝ) :
      Tendsto (fun n => ∫ y, χ n y ∂ν) atTop (𝓝 ((ν : Measure ℝ).real univ)) := by
    simpa [integral_const] using tendsto_integral_of_dominated_convergence
      (μ := (ν : Measure ℝ)) (F := fun n y => χ n y) (f := fun _ => (1 : ℝ))
      (fun _ => 1) (fun n => (χ n).continuous.aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall (hχ n)) (.of_forall hone)
  constructor
  · intro t
    apply tendsto_nhds_unique (lim (X t))
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hu t ε hε] with n hn
    rw [← hrep]
    exact hn t le_rfl
  · intro t ht
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    apply tendsto_nhds_unique (lim (L t))
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hu t (ε/2) (half_pos hε)] with n hn
    rw [← hleft n t ht]
    refine lt_of_le_of_lt (le_of_tendsto (((hY n).tendsto_nhdsLT_leftLim t).dist
      (hM.tendsto_nhdsLT_leftLim t)) ?_) (half_lt_self hε)
    filter_upwards [self_mem_nhdsWithin] with r hr using (hn r (mem_Iio.mp hr).le).le

end
end G17Closed.Conditional
