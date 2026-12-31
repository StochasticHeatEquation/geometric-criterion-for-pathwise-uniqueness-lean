import Actual.Simple
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
variable {E : Type*} [TopologicalSpace E] {read : E → ℝ≥0 → ℝ → ℝ≥0}
    {a γ : ℝ} {g : Test} {T : ℝ≥0}

open Metric
variable {N K m : ℕ} {c : Node}

theorem supports (h : c ∈ grid N K m) : past m c ⊆ strip N := by
  have hs : edge m c.1 ≤ (N:ℝ) := (edge_mono m (show c.1 < c.1 + 1 by omega)).le.trans (fits h).2.1
  rw [strip,NNReal.coe_natCast]
  exact (earlier (fits h).1).trans (prod_mono (Ioc_subset_Ioc_right hs) Subset.rfl)

omit [TopologicalSpace E] in
theorem clipped (b : Scheme a) (h : 0 < γ) (h' : γ ≤ 1)
    {M : ℝ} (hm : ∀ z, ‖g z‖ ≤ M) (K : ℕ) (x : E) (z : Plane) :
    ‖part b γ g read K x z‖ ≤ M * (K:ℝ)^γ := by
  rw [part,norm_mul,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul (hm _) (mark_bound b h.le h' _ _) ENNReal.toReal_nonneg
    ((norm_nonneg _).trans (hm (0,0)))

omit [TopologicalSpace E] in
theorem local_gap (b : Scheme a) (h : 0 < γ) (h' : γ ≤ 1) (ha : 0 < a)
    (hg : Good g) (x : E) (hx : Measurable (part b γ g read K x)) (N : ℕ) :
    Tendsto (fun m => gap a N (simple N K m (part b γ g read K x))
      (part b γ g read K x)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := hg.2
  refine simple_gap ha hx (clipped b h h' hM K x) ?_ N
  intro z hz
  have hK : ¬ |z.2| ≤ K := fun h0 => hz ⟨by linarith [(abs_le.mp h0).1],
    by linarith [(abs_le.mp h0).2]⟩
  simp [part,coefficient,hK]

theorem coeff_cont (b : Scheme a) (h : 0 < γ) (h' : γ ≤ 1) (ha : 1 ≤ a)
    (hj : 1 ≤ γ*a) (hj' : γ*a ≤ 2) (hg : Good g) (hr : Coords read)
    (hc : c ∈ grid N K m) :
    Continuous (fun x => coeff m c (part b γ g read K x)) := by
  obtain ⟨M,hM⟩ := hg.2
  let μ := (volume : Measure Plane).restrict (past m c)
  have hμ : μ ≤ Clock.spaceTime N := by
    rw [on_strip]
    exact Measure.restrict_mono (supports hc) le_rfl
  have hfin : μ univ ≠ ∞ := by
    rw [show μ = _ from rfl, Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top.ne
  have hm := part_meas b γ hg hr K
  have hi (x) : Integrable (part b γ g read K x) μ :=
    ((locallyIntegrable_const (M * (K:ℝ)^γ)).mono (hm x).aestronglyMeasurable
      (ae_of_all _ fun z => (clipped b h h' hM K x z).trans (le_abs_self _))).integrableOn_isCompact
        (isCompact_closedBall ..)
  simp only [coeff,setAverage_eq,smul_eq_mul]
  refine continuous_const.mul ?_
  apply continuous_iff_continuousAt.mpr
  intro x
  have ht := clip_motion b h h' (zero_lt_one.trans_le ha) hj hj' hg hr x N
    (tendsto_id (x:=𝓝 x)) (fun _ => K)
  let p := ENNReal.ofReal a
  have hcst : μ univ ^ (1/(1:ℝ≥0∞).toReal - 1/p.toReal) ≠ ∞ := by
    rw [ENNReal.toReal_one,one_div_one,show p.toReal = a from ENNReal.toReal_ofReal (by linarith)]
    exact (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr
      (div_le_self zero_le_one ha)) hfin).ne
  have ht' := ENNReal.Tendsto.mul_const ht (Or.inr hcst)
  rw [zero_mul] at ht'
  apply tendsto_sub_nhds_zero_iff.mp
  rw [tendsto_zero_iff_eNorm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun _ => bot_le) ?_
  intro y
  have hu := ((hi y).sub (hi x)).aestronglyMeasurable
  change ‖(∫ z, part b γ g read K y z ∂μ) - (∫ z, part b γ g read K x z ∂μ)‖ₑ ≤ _
  rw [← integral_sub (hi y) (hi x)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine (eLpNorm_one_eq_lintegral_eNorm hu).symm.le.trans ?_
  exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.one_le_ofReal.mpr ha) hu).trans
    (mul_le_mul' (eLpNorm_mono_measure _ hμ) le_rfl)

theorem simple_cont (b : Scheme a) (h : 0 < γ) (h' : γ ≤ 1) (ha : 1 ≤ a)
    (hj : 1 ≤ γ*a) (hj' : γ*a ≤ 2) (hg : Good g) (hr : Coords read)
    (x : E) (N K m : ℕ) :
    Tendsto (fun y => gap a N (simple N K m (part b γ g read K y))
      (simple N K m (part b γ g read K x))) (𝓝 x) (𝓝 0) := by
  let w := fun c y => coeff m c (part b γ g read K y)
  let d := fun c y => (tile m c).indicator (fun _ => w c y - w c x)
  let p := ENNReal.ofReal a
  have h0 := zero_lt_one.trans_le ha
  have ht (c) (hc : c ∈ grid N K m) : Tendsto (fun y => eLpNorm (d c y) p (Clock.spaceTime N))
      (𝓝 x) (𝓝 0) := by
    have hv : (Clock.spaceTime N) (tile m c) ≠ ∞ := by
      rw [Clock.spaceTime,tile,Measure.prod_prod]
      refine ENNReal.mul_ne_top (ne_top_of_le_ne_top ?_ (Measure.restrict_apply_le ..)) ?_ <;>
        simp [Real.volume_Ioc]
    have hu : Tendsto (w c) (𝓝 x) (𝓝 (w c x)) := (coeff_cont b h h' ha hj hj' hg hr hc).continuousAt
    have hl := ENNReal.Tendsto.mul_const (hu.sub (tendsto_const_nhds (x:=w c x))).eNorm
      (Or.inr (ENNReal.rpow_lt_top_of_nonneg (show 0 ≤ 1/p.toReal by positivity) hv).ne)
    simpa only [d,eLpNorm_indicator_const (tile_meas ..).nullMeasurableSet
      (show p ≠ 0 from (ENNReal.ofReal_pos.mpr h0).ne') (show p ≠ ∞ from ENNReal.ofReal_ne_top),
      sub_self,eNorm_zero,zero_mul] using hl
  have hl := tendsto_finsetSum (grid N K m) ht
  simp only [Finset.sum_const_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => bot_le) ?_
  intro y
  have he : simple N K m (part b γ g read K y) - simple N K m (part b γ g read K x) =
      ∑ c ∈ grid N K m, d c y := by
    ext z
    simp only [Pi.sub_apply,simple,← Finset.sum_sub_distrib,Finset.sum_apply,d,w]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hz : z ∈ tile m c <;> simp [hz]
  dsimp only
  rw [gap,he]
  exact eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr ha)
end SHEClosed.Actual.Limit
