import Unified.BetaInversion.Tail

namespace Unified.BetaInversion
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology

theorem S0_tail_eq {p v : ℝ} (hv : 0 < v) (B : ℝ → ℝ) :
    S0 p B v = (Real.Gamma p)⁻¹ * v * ∫ w in Ioi v, (w-v)^(p-1) * tailG p B w := by
  rw [S0_substitution hv, integral_const_mul, ← mul_assoc]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w hw
  dsimp only
  rw [tailG_eq (hv.trans hw)]
  ring

theorem T0_S0 {p z : ℝ} (hp : 0 < p) (hp1 : p < 1) (hz : 0 < z)
    {B : ℝ → ℝ} (hB : BoundedEulerC1 B) :
    T0 p (S0 p B) z = B z := by
  rw [T0_substitution hz]
  have h1 : (∫ w in Ioi z, z^p * ((w-z)^(-p) * S0 p B w / w)) =
      z^p * (Real.Gamma p)⁻¹ * ∫ v in Ioi z, (v-z)^(-p) * ∫ w in Ioi v, (w-v)^(p-1) * tailG p B w := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    dsimp only
    rw [S0_tail_eq (hz.trans hv)]
    field_simp [(hz.trans hv).ne']
  rw [h1, triangleKernel_swap hp hp1 (tailG_measurable hB) (tailG_integrable hp hz hB),
    tailG_integral hp hz hB]
  have hpz : z^p*z^(-p)=1 := by rw [← Real.rpow_add hz, add_neg_cancel, Real.rpow_zero]
  have hG1 := (Real.Gamma_pos_of_pos (sub_pos.mpr hp1)).ne'
  have hG2 := (Real.Gamma_pos_of_pos hp).ne'
  calc
    _ = (z^p*z^(-p))*B z := by field_simp [hG1,hG2]
    _ = B z := by rw [hpz,one_mul]

#print axioms T0_S0
end Unified.BetaInversion
