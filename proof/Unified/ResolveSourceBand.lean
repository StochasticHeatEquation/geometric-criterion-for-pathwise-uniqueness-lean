import Unified.ResolveSourceBase

/-! Uniform spatial majorant on a compact interval of positive heat lags. -/
open MeasureTheory Set Filter Topology SheTheorem Real
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Resolve.Source

variable {a d b : ℝ}
private lemma kernel_band (hd : 0 < d) (hdb : d ≤ b) {r : ℝ} (hr : r ∈ Icc d b) (x : ℝ) :
    heatKernel r x ≤ ((√(2*π*d))⁻¹ * √(2*π*b)) * heatKernel b x := by
  have hr' := hd.trans_le hr.1
  have hb := hd.trans_le hdb
  have hb' : 0 < √(2*π*b) := by positivity
  rw [heatKernel,heatKernel,ite_eq_left hr',ite_eq_left hb,mul_assoc _ (√_),
    ← mul_assoc (√(2*π*b)),mul_inv_cancel₀ hb'.ne',one_mul]
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · exact inv_anti₀ (by positivity) (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr.1 (by positivity)))
  · apply exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hr.2])

theorem flow_band (f : Probe) (hd : 0 < d) (hdb : d ≤ b)
    {r : ℝ} (hr : r ∈ Icc d b) (x : ℝ) :
    (f.flow r).f x ≤ ((√(2*π*d))⁻¹ * √(2*π*b)) * (f.flow b).f x := by
  have hr' := hd.trans_le hr.1
  have hb := hd.trans_le hdb
  rw [f.flow_apply hr'.le,f.flow_apply hb.le,f.smooth_def hr',f.smooth_def hb,← integral_const_mul]
  have hi : Integrable (fun y => heatKernel b (x-y) * f.f y) := by
    exact (integrable_heatKernel_sub hb x).mul_bdd f.f.continuous.aestronglyMeasurable
      (ae_of_all _ f.f.norm_coe_le_norm)
  apply integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg
    (heatKernel_nonneg _ _) (f.pos y)) (hi.const_mul _)
  filter_upwards with y
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (kernel_band hd hdb hr _) (f.pos _)

theorem band (f : Probe) (ha : 1 ≤ a) (hd : 0 < d) (hdb : d ≤ b) :
    ∃ w : ℝ → ℝ, Measurable w ∧ Integrable w ∧ (∀ x, 0 ≤ w x) ∧
      ∀ r ∈ Icc d b, ∀ x, (f.flow r).f x ^ a ≤ w x := by
  let C := (1+‖f.f‖)^(a-1)
  let M := ((√(2*π*d))⁻¹ * √(2*π*b))
  refine ⟨fun x => C * (M * (f.flow b).f x),
    measurable_const.mul (measurable_const.mul (f.flow b).f.continuous.measurable),
    ((f.flow b).int.const_mul M).const_mul C,fun x =>
      mul_nonneg (by unfold C; positivity) (mul_nonneg (by unfold M; positivity)
        ((f.flow b).pos x)),?_⟩
  intro r hr x
  let z := (f.flow r).f x
  have hz : 0 ≤ z := (f.flow r).pos _
  have hz' : z ≤ 1+‖f.f‖ := (le_abs_self _).trans
    ((Mild.heat_bound f.f ((√r)^2) x).trans (le_add_of_nonneg_left zero_le_one))
  change z ^ a ≤ _
  rw [show z ^ a = z ^ (a-1) * z by
    rw [← rpow_add_one' hz (by linarith : a-1+1 ≠ 0),sub_add_cancel]]
  exact mul_le_mul (rpow_le_rpow hz hz' (sub_nonneg.mpr ha))
    (flow_band f hd hdb hr x) hz (by unfold C; positivity)
end Unified.Resolve.Source
#print axioms Unified.Resolve.Source.band
