import Unified.Local16.LogMoment
import Unified.Local16.EntropyScalar

/-! Finite original entropy at deterministic times, from the strictly
higher moment of the upper solution. -/
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

theorem entropy_le_power {x q : ℝ} (hx : 0 ≤ x) (hq : 1 < q) :
    entropy x ≤ 5 + (((q-1)/2)^2)⁻¹ * x^q := by
  have hp : 0 ≤ (log x)^2 - log x + 1 := by nlinarith [sq_nonneg (log x - 1/2)]
  unfold entropy
  linarith [mul_nonneg hx hp,log_square_power hx hq]

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X Y : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ}

theorem entropy_finite [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hg : γ < 1) (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) (t : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (entropy (massDifference X Y ω t)) ∂P) < ∞ := by
  obtain ⟨q,hq,hqa,hprod⟩ := choose_power a hγ hg
  have hp := ratio_power ha hA hξ hγ hg hx ho zero_lt_one hq.le hqa hprod t
  let C := (((q-1)/2)^2)⁻¹
  have hc : 0 ≤ C := by unfold C; positivity
  have hf : (∫⁻ ω, ENNReal.ofReal 5 + ENNReal.ofReal C *
      peak (size (ratio X Y 1)) t ω ^ q ∂P) < ∞ := by
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp⟩
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hf
  filter_upwards [ratio_nonneg ho zero_lt_one] with ω hw
  have hm : 0 ≤ massDifference X Y ω t := by simpa only [ratio,div_one] using hw t
  have hb : ENNReal.ofReal (massDifference X Y ω t) ≤ peak (size (ratio X Y 1)) t ω := by
    have h : size (ratio X Y 1) t ω ≤ peak (size (ratio X Y 1)) t ω :=
      le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
    simpa only [size,Real.eNorm_eq_ofReal_abs,ratio,div_one,abs_of_nonneg hm] using h
  refine (ENNReal.ofReal_le_ofReal (entropy_le_power hm hq)).trans ?_
  rw [ENNReal.ofReal_add (by norm_num) (mul_nonneg hc (Real.rpow_nonneg hm _)),
    ENNReal.ofReal_mul hc,← ENNReal.ofReal_rpow_of_nonneg hm (zero_lt_one.trans hq).le]
  exact add_le_add le_rfl (mul_le_mul_right (ENNReal.rpow_le_rpow hb (zero_lt_one.trans hq).le) _)

end Unified.Local16
