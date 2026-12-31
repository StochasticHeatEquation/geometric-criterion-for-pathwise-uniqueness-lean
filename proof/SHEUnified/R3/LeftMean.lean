import SHEUnified.R3.PositiveMean
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter Topology Unified.Theory13 Unified.Theory14
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

/-- At a discrepancy a rational separates the value from the left
limit. The point is left-isolated in the corresponding level set. -/
theorem left_discrepancies (x u : ℝ≥0 → ℝ) (A : Set ℝ≥0)
    (h : ∀ s ∈ A, Tendsto x (𝓝[<] s) (𝓝 (u s))) :
    {s ∈ A | x s ≠ u s}.Countable := by
  let lower (q : ℚ) := {s | x s < (q : ℝ)}
  let upper (q : ℚ) := {s | (q : ℝ) < x s}
  let iso (B : Set ℝ≥0) := {s ∈ B | 𝓝[B ∩ Iio s] s = ⊥}
  have hc (B : Set ℝ≥0) : (iso B).Countable := countable_setOfPred_isolated_left_within
  refine (countable_iUnion fun q : ℚ => (hc (lower q)).union (hc (upper q))).mono ?_
  rintro s ⟨hs,hne⟩
  rcases lt_or_gt_of_ne hne with hl | hg
  · obtain ⟨q,hx,hu⟩ := exists_rat_btwn hl
    refine mem_iUnion.mpr ⟨q,Or.inl ⟨hx,eventually_false_iff_eq_bot.mp ?_⟩⟩
    have hu' : ∀ᶠ t in 𝓝[<] s, (q : ℝ) < x t := (h s hs) (Ioi_mem_nhds hu)
    have he : ∀ᶠ t in 𝓝[lower q ∩ Iio s] s, (q : ℝ) < x t :=
      hu'.filter_mono (nhdsWithin_mono s inter_subset_right)
    filter_upwards [self_mem_nhdsWithin,he] with t ht he'
    exact (show x t < (q : ℝ) from ht.1).not_ge he'.le
  · obtain ⟨q,hu,hx⟩ := exists_rat_btwn hg
    refine mem_iUnion.mpr ⟨q,Or.inr ⟨hx,eventually_false_iff_eq_bot.mp ?_⟩⟩
    have hu' : ∀ᶠ t in 𝓝[<] s, x t < (q : ℝ) := (h s hs) (Iio_mem_nhds hu)
    have he : ∀ᶠ t in 𝓝[upper q ∩ Iio s] s, x t < (q : ℝ) :=
      hu'.filter_mono (nhdsWithin_mono s inter_subset_right)
    filter_upwards [self_mem_nhdsWithin,he] with t ht he'
    exact (show (q : ℝ) < x t from ht.1).not_ge he'.le

variable {D : Finset ℤ} {Ω : Type} {τ : Ω → WithTop ℝ≥0}
    {x u : ℝ≥0 × Ω → ℤ → ℝ} {R : ℝ} {f : ℤ → ℝ}
    {L : Dual.Model D} {T : ℝ≥0} {N : ℤ → Ω → Measure Dual.Raw}

/-- The drift integral only sees the sites in D. No assumption on the
number, location, or size of the discontinuities is used. -/
theorem stopped_drift_eq (L : Dual.Model D) (T : ℝ≥0) (ω : Ω)
    (hl : ∀ (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ τ ω → ∀ j ∈ D,
      Tendsto (fun r => x (r,ω) j) (𝓝[<] s) (𝓝 (u (s,ω) j)))
    {i : ℤ} (hi : i ∈ D) :
    (∫ s, Dual.rawDrift L (live τ x (s,ω)) i ∂clock T) =
      ∫ s, Dual.rawDrift L (live τ u (s,ω)) i ∂clock T := by
  let A := {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω}
  have he (j : ↥D) : ∀ᵐ s ∂clock T, live τ x (s,ω) j = live τ u (s,ω) j := by
    have hc := left_discrepancies (fun s => x (s,ω) j) (fun s => u (s,ω) j) A
      (fun s hs => hl s hs.1 hs.2 j j.property)
    filter_upwards [hc.ae_notMem (clock T)] with s hs
    by_cases h : 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω
    · have he' : x (s,ω) j = u (s,ω) j := by
        by_contra hne
        exact hs ⟨h,hne⟩
      simp only [live,if_pos h,he']
    · simp only [live,if_neg h]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr he] with s hs
  have hval (j : ℤ) (hj : j ∈ D) : live τ x (s,ω) j = live τ u (s,ω) j := hs ⟨j,hj⟩
  have hext (j : ℤ) : ext0 D (live τ x (s,ω)) j = ext0 D (live τ u (s,ω)) j := by
    unfold ext0
    by_cases hj : j ∈ D
    · simp only [if_pos hj,hval j hj]
    · simp only [if_neg hj]
  unfold Dual.rawDrift
  change (ext0 D (live τ x (s,ω)) (i - 1) + ext0 D (live τ x (s,ω)) (i + 1) -
    2 * live τ x (s,ω) i) / (2 * L.l ^ 2) -
    (∫ z in Ici L.ε, z ∂L.κ) * L.e i * (live τ x (s,ω) i) ^ L.α = _
  rw [hext,hext,hval i hi] <;> rfl

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

/-- For the stopped process the event of crossing by s can be read from
its current mass, including the crossing jump. -/
theorem crossing_time (L : Dual.Model D)
    (hx : ∀ s : ℝ≥0, ∀ i ∈ D, Measurable[F s] (fun ω => x (s,ω) i))
    (hit : ∀ ω (s : ℝ≥0), τ ω ≤ (s : WithTop ℝ≥0) ↔ R ≤ mass D L.l (x (s,ω))) :
    IsStoppingTime F τ := by
  intro s
  have hm : Measurable[F s] (fun ω => mass D L.l (x (s,ω))) := by
    let : MeasurableSpace Ω := F s
    exact measurable_const.mul (Finset.measurable_fun_sum D (hx s))
  have he : {ω | τ ω ≤ (s : WithTop ℝ≥0)} =
      (fun ω => mass D L.l (x (s,ω))) ⁻¹' Ici R := Set.ext fun ω => hit ω s
  rw [he]
  exact hm measurableSet_Ici

/-- A single integrated coordinate equation is sufficient. The stop and
left/current agreement do not have to be supplied as separate proofs. -/
theorem stopped_mean_of_equation
    (H : PositiveCompensation L T P F N)
    (hf : ∀ i ∈ D, 0 ≤ f i) (hR : mass D L.l f < R)
    (hx : ∀ s : ℝ≥0, ∀ i ∈ D, Measurable[F s] (fun ω => x (s,ω) i))
    (hp : ∀ ω s, ∀ i ∈ D, 0 ≤ x (s,ω) i)
    (hit : ∀ ω (s : ℝ≥0), τ ω ≤ (s : WithTop ℝ≥0) ↔ R ≤ mass D L.l (x (s,ω)))
    (hl : ∀ ω (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ τ ω → ∀ j ∈ D,
      Tendsto (fun r => x (r,ω) j) (𝓝[<] s) (𝓝 (u (s,ω) j)))
    (eqn : ∀ᵐ ω ∂P, ∀ i ∈ D, x (T,ω) i = f i +
      (∫ s, Dual.rawDrift L (live τ x (s,ω)) i ∂clock T) +
      (Events.rawJump (Dual.positive N i) (Events.threshold L τ u i) ω).toReal / L.l) :
    Integrable (fun ω => mass D L.l (x (T,ω))) P ∧
    (∫ ω, mass D L.l (x (T,ω)) ∂P) ≤ mass D L.l f ∧
    P.real {ω | τ ω ≤ (T : WithTop ℝ≥0)} ≤ mass D L.l f / R := by
  have hstop := crossing_time L hx hit
  have hr : 0 < R := lt_of_le_of_lt (mul_nonneg L.hl.le (Finset.sum_nonneg hf)) hR
  have pre (ω : Ω) (s : ℝ≥0) (hs : (s : WithTop ℝ≥0) < τ ω) :
      (∀ i ∈ D, 0 ≤ x (s,ω) i) ∧ mass D L.l (x (s,ω)) < R :=
    ⟨hp ω s,lt_of_not_ge (mt (hit ω s).mpr hs.not_ge)⟩
  have hw (i : ℤ) (hi : i ∈ D) : Measurable[F.predictable] (fun p => live τ u p i) := by
    simp only [live,ite_apply,Pi.zero_apply]
    exact stopped_left (x := fun p => x p i) (u := fun p => u p i) hstop
      (fun s => hx s i hi) (fun ω s hs ht => hl ω s hs ht i hi)
  have hpos p := (before_bound hr.le pre hl p).1
  have hmass p := (before_bound hr.le pre hl p).2
  have hz : ∀ᵐ z ∂L.κ.restrict (Ici L.ε), 0 ≤ z :=
    (ae_restrict_mem measurableSet_Ici).mono fun _ h => L.hε.le.trans h
  have hv : Measurable (fun ω => mass D L.l (x (T,ω))) := by
    unfold mass
    exact measurable_const.mul (Finset.measurable_fun_sum D fun i hi =>
      (hx T i hi).mono (F.le T) le_rfl)
  let b := ∫ z in Ici L.ε, z ∂L.κ
  have hd : ∀ᵐ ω ∂P, Dynamics D L.l L.α b L.e f (clock T) (extendInput L T N)
      (live τ u) (fun a => x (T,a)) ω := by
    filter_upwards [eqn] with ω h
    refine split_drift L.hl L.hα hw hpos hmass (x := live τ u) ?_ (ae_of_all _ fun _ => rfl)
    intro i hi
    have hj := Source.same_jump (extendInput L T N) i ω (Events.threshold L τ u i)
    rw [positive_extend] at hj
    have he := h i hi
    rw [stopped_drift_eq L T ω (hl ω) hi,hj] at he
    exact he
  obtain ⟨hi,hm⟩ := stopped_mean (b := b) L.hl L.hα L.binary (extend_compensator H) L.moment hz
    rfl hw hpos hmass hd hv.aestronglyMeasurable (ae_of_all _ fun ω => hp ω T)
  refine ⟨hi,hm,exit_bound hr (fun ω h => (hit ω T).mp h) ?_ hi hm⟩
  exact ae_of_all _ fun ω => mul_nonneg L.hl.le (Finset.sum_nonneg (hp ω T))

end SHEUnified.R3
