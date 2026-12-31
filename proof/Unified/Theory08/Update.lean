import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Unified.Theory08

def update (n : Measure ℝ) (t ξ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (1 + ξ)) • (n + ENNReal.ofReal ξ • Measure.dirac t)

def g (t : ℝ) := Real.exp (-t^2 / 2)
def K (t s : ℝ) := Real.exp (-(119/100) * |t-s|)
def G (n : Measure ℝ) := ∫ t, g t ∂n
def f (n : Measure ℝ) (t : ℝ) := ∫ s, K t s ∂n
def C (n : Measure ℝ) := ∫ t, f n t ∂n

variable {n : Measure ℝ} {ξ : ℝ}

theorem update_integral (hξ : 0 ≤ ξ) (t : ℝ) {u : ℝ → ℝ} (hu : Integrable u n) :
    ∫ s, u s ∂update n t ξ = ((∫ s, u s ∂n) + ξ * u t) / (1 + ξ) := by
  have hd : Integrable u (Measure.dirac t) := integrable_dirac (by simp)
  rw [update, integral_smul_measure, integral_add_measure hu
    (hd.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hξ, ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul]
  ring

theorem update_probability [IsProbabilityMeasure n] (hξ : 0 ≤ ξ) (t : ℝ) :
    IsProbabilityMeasure (update n t ξ) := by
  constructor
  simp only [update, smul_apply, add_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) hξ,
    ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity), ENNReal.ofReal_one]

theorem K_symm (t s : ℝ) : K t s = K s t := by simp [K, abs_sub_comm]
theorem K_diag (t : ℝ) : K t t = 1 := by simp [K]
theorem K_bound (t s : ℝ) : ‖K t s‖ ≤ 1 := by
  rw [K, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _)

variable [IsFiniteMeasure n]

theorem g_int : Integrable g n := by
  refine (integrable_const (1 : ℝ)).mono' (by unfold g; fun_prop) (Filter.Eventually.of_forall ?_)
  intro t
  rw [g, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

theorem K_int (t : ℝ) : Integrable (K t) n :=
  (integrable_const (1 : ℝ)).mono' (by unfold K; fun_prop) (Filter.Eventually.of_forall (K_bound t))

theorem f_int (m : Measure ℝ) [IsFiniteMeasure m] : Integrable (f m) n := by
  have hm : StronglyMeasurable (Function.uncurry K) := by
    unfold Function.uncurry K
    fun_prop
  refine (integrable_const (1 * m.real Set.univ)).mono' hm.integral_prod_right.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (K_bound t))

theorem G_update (hξ : 0 ≤ ξ) (t : ℝ) :
    G (update n t ξ) = (G n + ξ * g t) / (1 + ξ) :=
  update_integral hξ t g_int

theorem f_update (hξ : 0 ≤ ξ) (t s : ℝ) :
    f (update n t ξ) s = (f n s + ξ * K t s) / (1 + ξ) := by
  rw [K_symm t s]
  exact update_integral hξ t (K_int s)

theorem C_update (hξ : 0 ≤ ξ) (t : ℝ) :
    C (update n t ξ) = (C n + 2 * ξ * f n t + ξ^2) / (1 + ξ)^2 := by
  have : IsFiniteMeasure (update n t ξ) := by
    have := (Measure.dirac t).smul_finite (c := ENNReal.ofReal ξ) ENNReal.ofReal_ne_top
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold C
  rw [update_integral hξ t (f_int _), f_update hξ, K_diag]
  simp_rw [f_update hξ]
  rw [integral_div, integral_add (f_int n) ((K_int t).const_mul ξ), integral_const_mul]
  change (((∫ s, f n s ∂n) + ξ * f n t) / (1 + ξ) + ξ * ((f n t + ξ * 1) / (1 + ξ))) /
    (1 + ξ) = _
  have hp : 0 < 1 + ξ := by positivity
  field_simp
  ring

end Unified.Theory08
