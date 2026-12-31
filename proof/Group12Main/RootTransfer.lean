import Group12Main.Intensity
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.Group12.Increment

theorem intensity_upper {a γ : ℝ} (hg : 0 ≤ γ) (u v : ℝ≥0) :
    intensity (a*γ) u v ≤ (((((u+v:ℝ≥0):ℝ)^γ).toNNReal : ℝ≥0∞)^a) := by
  refine (tsub_le_self : intensity (a*γ) u v ≤
    ((u:ℝ≥0∞)+(v:ℝ≥0∞))^(a*γ)).trans_eq ?_
  rw [mul_comm, ENNReal.rpow_mul,← ENNReal.coe_add,← ENNReal.coe_rpow_of_nonneg _ hg]
  have e : (u+v)^γ = (((u+v : ℝ≥0):ℝ)^γ).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_rpow,Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  rw [e]

theorem smaller_clock {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} {U V : Ω → E → ℝ≥0} {a γ : ℝ}
    (pa : 0 < a) (pg : 0 ≤ γ) {C : ℝ≥0∞}
    (bd : (∫⁻ ω, (∫⁻ z, (((((U ω z + V ω z:ℝ≥0):ℝ)^γ).toNNReal : ℝ≥0∞)^a)
      ∂μ)^(1/a:ℝ) ∂P) ≤ C) :
    (∫⁻ ω, (∫⁻ z, intensity (a*γ) (U ω z) (V ω z) ∂μ)^(1/a:ℝ) ∂P) ≤ C :=
  (lintegral_mono fun _ => ENNReal.rpow_le_rpow
    (lintegral_mono fun _ => intensity_upper pg _ _) (one_div_pos.mpr pa).le).trans bd

end SHEUnified.Group12.Increment
end

#check SHEUnified.Group12.Increment.intensity_upper
#print axioms SHEUnified.Group12.Increment.intensity_upper
#check SHEUnified.Group12.Increment.smaller_clock
#print axioms SHEUnified.Group12.Increment.smaller_clock
