import G19TwoDrivers
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open Filter
variable {a : Stable.Index} {r s : ℝ} {g : ℝ → ℝ≥0∞}

theorem scale_marks (a : Stable.Index) (hr : 0 < r) :
    (marks a).map (fun z => r*z) = ENNReal.ofReal (r^a.val) • marks a := by
  have h := Local17.Zoom.Jump.mark_map a (inv_pos.mpr hr)
  simp_rw [div_inv_eq_mul,mul_comm _ r,Real.inv_rpow hr.le,Real.rpow_neg hr.le,inv_inv] at h
  exact h

theorem cost_marks (a : Stable.Index) (hr : 0 ≤ r) (hg : Measurable g) (hz : g 0 = 0) :
    (∫⁻ z, g (r*z) ∂marks a) = ENNReal.ofReal (r^a.val) * ∫⁻ z, g z ∂marks a := by
  rcases hr.eq_or_lt with e|h
  · rw [← e,Real.zero_rpow (zero_lt_one.trans a.property.1).ne']
    simp [hz]
  rw [← lintegral_map hg (show Measurable (fun z => r*z) from measurable_const.mul measurable_id),
    scale_marks a h,lintegral_smul_measure,smul_eq_mul]

theorem mix_marks (hr : 0 ≤ r) (hs : 0 ≤ s) (e : r^a.val + s^a.val = 1)
    (hg : Measurable g) (hz : g 0 = 0) :
    (∫⁻ z, g (r*z) ∂marks a) + (∫⁻ z, g (s*z) ∂marks a) = ∫⁻ z, g z ∂marks a := by
  rw [cost_marks a hr hg hz,cost_marks a hs hg hz,← add_mul,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hr _) (Real.rpow_nonneg hs _),e,ENNReal.ofReal_one,one_mul]

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.scale_marks
#print axioms SHEUnified.Group19.Triangle.scale_marks
#check @SHEUnified.Group19.Triangle.cost_marks
#print axioms SHEUnified.Group19.Triangle.cost_marks
#check @SHEUnified.Group19.Triangle.mix_marks
#print axioms SHEUnified.Group19.Triangle.mix_marks

