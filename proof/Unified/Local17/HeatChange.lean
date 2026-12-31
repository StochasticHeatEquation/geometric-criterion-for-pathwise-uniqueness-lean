import Unified.Local17.WhiteZoom
import Unified.Local17.ScaledGenerator

/-! The heat test has one extra factor √T relative to a spatial test.
Both formulas retain the original pole and the terminal cutoff. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}

open Physical (FM focus powerIndex)
open Gaussian

theorem exponent (γ : ℝ) (hg : γ < 1) :
    powerIndex 2 γ * γ + 3/4 = powerIndex 2 γ + 1/2 := by
  nlinarith [Rescale.scalingBalance (by norm_num : (0:ℝ)<2) hg]

theorem coefficient (hT : 0 < T) {γ : ℝ} (hg : γ < 1) (k : ℝ) (hk : k = powerIndex 2 γ) :
    factor T * ((T:ℝ)^(-k))^γ = (T:ℝ)^(-k-1/2) := by
  have ht := NNReal.coe_pos.mpr hT
  rw [factor,← Real.rpow_mul ht.le,← Real.rpow_add ht]
  congr 1
  rw [hk]
  linarith [exponent γ hg]

theorem heat_change (hT : 0 < T) {r : ℝ} (hr : 0 < r) (x y z : ℝ) :
    heatKernel r (y-(z-x)/Real.sqrt T) =
      Real.sqrt T * heatKernel ((T:ℝ)*r) (x+Real.sqrt T*y-z) := by
  have ht := NNReal.coe_pos.mpr hT
  have hs := Real.sqrt_pos.mpr ht
  rw [show x+Real.sqrt T*y-z = Real.sqrt T*(y-(z-x)/Real.sqrt T) by field_simp; ring,
    SHEClosed.Weighted.scale_heat ht hr,mul_div_cancel₀ _ hs.ne']

theorem evolve (hT : 0 < T) {r : ℝ} (hr : 0 < r) (k x y : ℝ) (μ : FM) :
    HeatStart.evolve (focus T k x μ) r y =
      (T:ℝ)^(-k) * HeatStart.evolve μ ((T:ℝ)*r) (x+Real.sqrt T*y) := by
  have ht := NNReal.coe_pos.mpr hT
  change (∫ z, heatKernel r (y-z) ∂(ENNReal.ofReal ((T:ℝ)^(-k-1/2)) •
    (μ : Measure ℝ).map (fun z => (z-x)/Real.sqrt T))) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map (f:=fun z => heatKernel r (y-z))
      (φ:=fun z => (z-x)/Real.sqrt T) (by fun_prop)
      (((continuous_heatKernel hr).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)]
  simp_rw [heat_change hT hr x y,integral_const_mul]
  rw [← mul_assoc]
  conv_lhs => arg 1; rw [Real.sqrt_eq_rpow,← Real.rpow_add ht,sub_add_cancel]
  rfl

theorem heat_test (hT : 0 < T) {r : ℝ} {S : ℝ≥0} (hs : (S:ℝ) < r)
    (x y : ℝ) (t : ℝ≥0) (z : ℝ) :
    Mild.onTime S (MildKernel.φ r y) (t,z) = Real.sqrt T *
      Mild.onTime (T*S) (MildKernel.φ ((T:ℝ)*r) (x+Real.sqrt T*y)) (T*t,x+Real.sqrt T*z) := by
  have iff : T*t ∈ Ioc 0 (T*S) ↔ t ∈ Ioc 0 S := by
    simp only [mem_Ioc,mul_pos_iff_of_pos_left hT,mul_le_mul_iff_right₀ hT]
  unfold Mild.onTime
  by_cases m : t ∈ Ioc 0 S
  · rw [indicator_of_mem m,indicator_of_mem (iff.mpr m)]
    have ht := NNReal.coe_pos.mpr hT
    have hr : 0 < r-t := sub_pos.mpr ((NNReal.coe_le_coe.mpr m.2).trans_lt hs)
    simp only [MildKernel.φ,NNReal.coe_mul,← mul_sub,add_sub_add_left_eq_sub]
    rw [SHEClosed.Weighted.scale_heat ht hr,mul_div_cancel₀ _ (Real.sqrt_pos.mpr ht).ne']
  · rw [indicator_of_notMem m,indicator_of_notMem (mt iff.mp m),mul_zero]

omit m in
theorem heat_integrand (hT : 0 < T) {γ r : ℝ} (hg : γ < 1) {S : ℝ≥0} (hs : (S:ℝ) < r)
    (x y : ℝ) (u : Paths.Field Ω) (t : ℝ≥0) (w : Ω) (z : ℝ) :
    let k := powerIndex 2 γ
    factor T * integrand γ (field T k x u) (Mild.onTime S (MildKernel.φ r y)) t w z =
      (T:ℝ)^(-k) * integrand γ u
        (Mild.onTime (T*S) (MildKernel.φ ((T:ℝ)*r) (x+Real.sqrt T*y)))
        (T*t) w (x+Real.sqrt T*z) := by
  intro k
  have ht := NNReal.coe_pos.mpr hT
  have c := coefficient hT hg k rfl
  have e : factor T * ((T:ℝ)^(-k))^γ * Real.sqrt T = (T:ℝ)^(-k) := by
    rw [c,Real.sqrt_eq_rpow,← Real.rpow_add ht,sub_add_cancel]
  rw [integrand,integrand,field_coe hT,heat_test hT hs,
    Real.mul_rpow (by positivity) (NNReal.coe_nonneg _)]
  conv_rhs => lhs; rw [← e]
  ring

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.exponent
#print axioms Unified.Local17.Zoom.exponent
#check Unified.Local17.Zoom.coefficient
#print axioms Unified.Local17.Zoom.coefficient
#check Unified.Local17.Zoom.heat_change
#print axioms Unified.Local17.Zoom.heat_change
#check Unified.Local17.Zoom.evolve
#print axioms Unified.Local17.Zoom.evolve
#check Unified.Local17.Zoom.heat_test
#print axioms Unified.Local17.Zoom.heat_test
#check Unified.Local17.Zoom.heat_integrand
#print axioms Unified.Local17.Zoom.heat_integrand
