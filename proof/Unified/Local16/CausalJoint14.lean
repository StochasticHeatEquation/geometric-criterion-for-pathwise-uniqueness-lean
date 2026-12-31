import Unified.Local16.CausalVersion14
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
open MeasureTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Conv
open scoped NNReal ENNReal Topology Unified.Conv Classical
namespace SHEG14.Restrict

/-- A single Borel real-valued evaluation rule for all elements of the slab model.
The exceptional output points may depend on the input vector. -/
theorem evaluator_exists :
    ∃ e : Space × Plane → ℝ, Measurable e ∧
      ∀ u : Space, (fun x => e (u,x)) =ᵐ[volume] ⇑u := by
  let D : ℕ → Space := denseSeq Space
  let δ := fun k : ℕ => (2:ℝ)⁻¹ ^ k
  have existsNear (k : ℕ) (u : Space) : ∃ j, dist u (D j) < δ k :=
    (denseRange_denseSeq Space).exists_dist_lt u (by unfold δ; positivity)
  let a := fun (k : ℕ) (u : Space) => Nat.find (existsNear k u)
  have ha (k : ℕ) : Measurable (a k) :=
    measurable_find (existsNear k) fun j =>
      measurableSet_lt (measurable_id.dist (measurable_const (a:=D j))) measurable_const
  let g := fun k (y : Space × Plane) => D (a k y.1) y.2
  have hg (k) : Measurable (g k) := by
    have m : Measurable (fun z : ℕ × Plane => D z.1 z.2) :=
      measurable_from_prod_countable_right fun i =>
        (Lp.stronglyMeasurable (D i : Lp ℝ 2 (volume : Measure Plane))).measurable
    exact m.comp (((ha k).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun y => limsup (fun k => g k y) atTop,Measurable.limsup hg,?_⟩
  intro u
  let B (k : ℕ) (x : Plane) := ‖g k (u,x) - u x‖ₑ ^ (2:ℕ)
  have hm (k : ℕ) : Measurable (B k) :=
    (((hg k).comp measurable_prodMk_left).sub
      (Lp.stronglyMeasurable (u : Lp ℝ 2 (volume : Measure Plane))).measurable).eNorm.pow_const _
  have bound (k : ℕ) : (∫⁻ x, B k x ∂volume) ≤ (2:ℝ≥0∞)⁻¹ ^ k := by
    let b := D (a k u)
    have hd : dist b u < δ k := (dist_comm b u).trans_lt (Nat.find_spec (existsNear k u))
    have he : edist b u ≤ (2:ℝ≥0∞)⁻¹ ^ k := by
      rw [edist_dist]
      refine (ENNReal.ofReal_le_ofReal hd.le).trans_eq ?_
      unfold δ
      rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    have hi : (∫⁻ x, B k x ∂volume) = edist b u ^ (2:ℕ) := by
      rw [Lp.edist_def]
      have h := eLpNorm_nnreal_pow_eq_lintegral (μ:=(volume : Measure Plane))
        (f:=⇑b - ⇑u) (p:=(2:ℝ≥0)) (by norm_num)
        ((Lp.aestronglyMeasurable (b : Lp ℝ 2 (volume : Measure Plane))).sub
          (Lp.aestronglyMeasurable (u : Lp ℝ 2 (volume : Measure Plane))))
      norm_num [ENNReal.rpow_two] at h
      exact h.symm
    rw [hi,pow_two]
    have hu : (2:ℝ≥0∞)⁻¹ ^ k ≤ 1 := pow_le_one₀ bot_le (by norm_num)
    exact (mul_le_of_le_one_right bot_le (he.trans hu)).trans he
  have hfin : (∫⁻ x, ∑' k, B k x ∂volume) ≠ ∞ := by
    rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum bound)
    rw [ENNReal.tsum_geometric_two]
    norm_num
  filter_upwards [ae_lt_top (Measurable.tsum hm) hfin] with x hx
  have lim : Tendsto (fun k => g k (u,x)) atTop (𝓝 (u x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h0 := ENNReal.ofReal_pos.mpr hε
    filter_upwards [(ENNReal.tendsto_atTop_zero_of_tsum_ne_top (f:=fun j => B j x) hx.ne).eventually
      (gt_mem_nhds (pos_iff_ne_zero.mpr (pow_ne_zero 2 h0.ne')))] with k hk
    by_contra! hn
    rw [dist_eq_norm] at hn
    have hle := ENNReal.ofReal_le_ofReal hn
    rw [ofReal_norm] at hle
    exact (not_lt_of_ge (pow_le_pow_left₀ bot_le hle 2)) hk
  exact lim.limsup_eq

def evaluator := evaluator_exists.choose

theorem evaluator_meas : Measurable evaluator := evaluator_exists.choose_spec.1

theorem evaluator_ae (u : Space) : (fun x => evaluator (u,x)) =ᵐ[volume] ⇑u :=
  evaluator_exists.choose_spec.2 u

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {τ : Ω → ℝ≥0} {w : Plane → ℝ}
    {H K : ℝ≥0 → Ω → ℝ → Space}

def realization (H : ℝ≥0 → Ω → ℝ → Space) (z : (Ω × Plane) × Plane) :=
  evaluator (H z.1.2.1.toNNReal z.1.1 z.1.2.2,z.2)

theorem realization_meas (p : Tail.Pred F H) : Measurable (realization H) :=
  evaluator_meas.comp ((p.meas.comp measurable_fst).prodMk measurable_snd)

theorem realization_section (H : ℝ≥0 → Ω → ℝ → Space) (z : Ω × Plane) :
    (fun x => realization H (z,x)) =ᵐ[volume] ⇑(H z.2.1.toNNReal z.1 z.2.2) :=
  by
    simpa only [realization] using evaluator_ae (H z.2.1.toNNReal z.1 z.2.2)

/-- Equality on a single product measure. Both raw fields can be arbitrary representatives
of the indicated L²-valued classes. No evaluation of an uncountable family on a common
full-measure set of output points is assumed. -/
theorem from_product {g k : (Ω × Plane) × Plane → ℝ}
    (eg : ∀ᵐ z : (Ω × Plane) × Plane ∂(P.prod volume).prod volume,
      z.1.2.1.toNNReal ∈ Ioc (0:ℝ≥0) T → z.2 ∈ strip T → g z = realization H z)
    (ek : ∀ᵐ z : (Ω × Plane) × Plane ∂(P.prod volume).prod volume,
      z.1.2.1.toNNReal ∈ Ioc (0:ℝ≥0) T → z.2 ∈ strip T → k z = realization K z)
    (h : ∀ᵐ z : (Ω × Plane) × Plane ∂(P.prod volume).prod volume,
      let s := z.1.2.1.toNNReal
      s ∈ Ioc (0:ℝ≥0) T → z.2 ∈ strip T →
        (z.2.1 ≤ (s:ℝ) → g z = 0) ∧
        k z = if s ≤ τ z.1.1 then w z.2 * g z else 0) : AEInput P T τ w H K := by
  unfold AEInput
  filter_upwards [Measure.ae_ae_of_ae_prod eg,Measure.ae_ae_of_ae_prod ek,
    Measure.ae_ae_of_ae_prod h] with z eh el er
  dsimp only
  intro hs
  filter_upwards [eh,el,er,realization_section H z,realization_section K z]
    with x e₁ e₂ he h₁ h₂ hx
  have hg : g (z,x) = H z.2.1.toNNReal z.1 z.2.2 x := (e₁ hs hx).trans h₁
  have hk : k (z,x) = K z.2.1.toNNReal z.1 z.2.2 x := (e₂ hs hx).trans h₂
  rw [← hg,← hk]
  exact he hs hx

/-- The repaired classes have jointly measurable scalar representatives, and satisfy
the matching identities separately at every noise index. -/
theorem measurable_versions [F.IsRightContinuous]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hw : Measurable w) (hb : BoundedEarly T w)
    (p : Tail.Pred F H) (q : Tail.Pred F K) (h : AEInput P T τ w H K) :
    ∃ H' K', Tail.Pred F H' ∧ Tail.Pred F K' ∧
      Same P H H' ∧ Same P K K' ∧ Match T τ w H' K' ∧
      Measurable (realization H') ∧ Measurable (realization K') ∧
      ∀ z : Ω × Plane, z.2.1.toNNReal ∈ Ioc (0:ℝ≥0) T →
        ∀ᵐ x : Plane ∂volume, x ∈ strip T →
          (x.1 ≤ (z.2.1.toNNReal:ℝ) → realization H' (z,x) = 0) ∧
          realization K' (z,x) = if z.2.1.toNNReal ≤ τ z.1 then
            w x * realization H' (z,x) else 0 := by
  obtain ⟨H',K',p',q',eh,ek,hm⟩ := repair_both hτ hw hb p q h
  refine ⟨H',K',p',q',eh,ek,hm,realization_meas p',realization_meas q',?_⟩
  intro z hz
  filter_upwards [realization_section H' z, realization_section K' z,
    hm _ hz.1 hz.2 z.1 z.2.2] with x e₁ e₂ ehx hx
  change realization H' (z,x) = H' z.2.1.toNNReal z.1 z.2.2 x at e₁
  change realization K' (z,x) = K' z.2.1.toNNReal z.1 z.2.2 x at e₂
  rw [e₁,e₂]
  exact ehx hx

end SHEG14.Restrict
