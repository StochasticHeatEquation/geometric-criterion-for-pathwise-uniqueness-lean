import Unified.Local16.LogCost
import Unified.Local16.Homogeneous
import Unified.Local16.JumpFactor

/-! Exact predictable drift and square rates of the log transform. These are
integrals of the kernels, separate from a stochastic logarithm formula. -/
open MeasureTheory Set Filter Unified.Stable Unified.Stable.Laplace Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable (a : Index) {Ω : Type*} {H : Ω → ℝ≥0 → ℝ → ℝ}

theorem scaled_mark_clock {f : ℝ → ℝ} (hf : Measurable f) (h₀ : f 0 = 0)
    (hi : Integrable f (marks a)) (hn : ∀ z : ℝ, 0 < z → 0 ≤ f z)
    (ω : Ω) (T : ℝ≥0) (hp : ∀ s y, 0 ≤ H ω s y)
    (hm : Measurable (fun p : Point => H ω p.1 p.2.1 * p.2.2)) :
    (∫⁻ p in before T, ENNReal.ofReal (f (H ω p.1 p.2.1 * p.2.2)) ∂intensity a) =
      ENNReal.ofReal (∫ z, f z ∂marks a) * amplitudeClock a H 0 T ω := by
  have ht : before T =ᵐ[intensity a] Ioc 0 T ×ˢ univ := by
    filter_upwards [no_fixed_time a 0] with p h
    simp [before,pos_of_ne_zero h]
  have hc := (hf.comp hm).ennreal_ofReal
  erw [Measure.restrict_congr_set ht,intensity,← Measure.prod_restrict,
    Measure.restrict_univ,lintegral_prod _ hc.aemeasurable,amplitudeClock,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  erw [lintegral_prod _ (hc.comp measurable_prodMk_left).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  have he := marks_scale a hf.ennreal_ofReal (by simp [h₀]) (hp s y)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((marks_pos a).mono fun z hz => hn z hz)] at he
  rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hp s y),
    ENNReal.ofReal_rpow_of_nonneg (hp s y) (zero_lt_one.trans a.property.1).le,mul_comm (ENNReal.ofReal (∫ z, f z ∂marks a))]
  exact he

variable {a} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ}

theorem relative_log_clock (ha : MeasurableSet A)
    (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (hy : JumpEquation D (shifted A ξ γ) ν Y v) (T : ℝ≥0) (ω : Ω) :
    let R := relative A ξ γ X Y u v
    (∫⁻ p in before T, ENNReal.ofReal (logDrift (R ω p.1 p.2.1 * p.2.2)) ∂intensity a) =
      ENNReal.ofReal (c₁ a) * amplitudeClock a R 0 T ω ∧
    (∫⁻ p in before T, ENNReal.ofReal (logSquare (R ω p.1 p.2.1 * p.2.2)) ∂intensity a) =
      ENNReal.ofReal (c₂ a) * amplitudeClock a R 0 T ω := by
  intro R
  have hm : Measurable (fun p : Point => R ω p.1 p.2.1 * p.2.2) := by
    have h := ((jumpFactor_pred ha hx hy).measurable.comp
      (measurable_prodMk_left (x := ω))).sub (measurable_const (a := (1:ℝ)))
    convert h using 1
    funext p
    simp only [Pi.sub_apply,Function.comp_apply,jumpFactor,add_sub_cancel_left,R,mul_comm]
  constructor
  · exact scaled_mark_clock a (f := logDrift) (by unfold logDrift; fun_prop)
      (by simp [logDrift]) (logDrift_integrable a) (fun _ h => (logDrift_pos h).le)
      ω T (relative_nonneg ω) hm
  · exact scaled_mark_clock a (f := logSquare) (by unfold logSquare; fun_prop)
      (by simp [logSquare]) (logSquare_integrable a)
      (fun _ h => (logDrift_pos h).le.trans (logDrift_le h)) ω T (relative_nonneg ω) hm

end Unified.Local16
