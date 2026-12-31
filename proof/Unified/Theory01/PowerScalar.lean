import Unified.FlowMeasurable
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter SheTheorem Unified.Absorption
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.PowerHeat

abbrev Field := ℝ → ℝ → ℝ

def beta (α : ℝ) := (3-α)/2
def weight (α t : ℝ) := t ^ ((1-α)/2)
def price (α R : ℝ) := α * R ^ (α-1)
def reaction (α : ℝ) (v : Field) : Field := fun t x => max 0 (v t x) ^ α
def heat (μ : Start) := HeatStart.evolve μ
def step (μ : Start) (α c : ℝ) (v : Field) : Field :=
  fun t x => heat μ t x - c * loss (reaction α v) t x

variable {α c R t s x y : ℝ}

theorem beta_pos (hu : α ≤ 2) : 0 < beta α := by unfold beta; linarith

theorem weight_nonneg (α : ℝ) (ht : 0 ≤ t) : 0 ≤ weight α t :=
  Real.rpow_nonneg ht _

theorem weight_int (hu : α ≤ 2) (ht : 0 < t) :
    IntegrableOn (weight α) (Ioo 0 t) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by linarith : -1 < (1-α)/2)

theorem weight_mass (hu : α ≤ 2) (ht : 0 < t) :
    (∫ r in Ioo 0 t, weight α r) = t ^ beta α / beta α := by
  unfold weight
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    integral_rpow (.inl (by linarith : -1 < (1-α)/2)),
    show (1-α)/2+1 = beta α by unfold beta; ring,
    Real.zero_rpow (beta_pos hu).ne', sub_zero]

theorem price_nonneg (ha : 1 < α) (hR : 0 ≤ R) : 0 ≤ price α R :=
  mul_nonneg (by linarith) (Real.rpow_nonneg hR _)

theorem price_scale (α : ℝ) (hR : 0 ≤ R) (ht : 0 < t) :
    price α (R / Real.sqrt t) = price α R * weight α t := by
  unfold price weight
  rw [Real.div_rpow hR (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le,
    show -(1/2 * (α-1)) = (1-α)/2 by ring, mul_assoc]

theorem pos_increment (ha : 1 < α) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ R) :
    |y ^ α - x ^ α| ≤ price α R * |y - x| := by
  rcases hxy.eq_or_lt with rfl | h
  · simp
  have hα : 0 ≤ α := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx h.le hα)),
    abs_of_pos (sub_pos.mpr h)]
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun u => u ^ α)
    (fun u => α * u ^ (α-1)) h (Real.continuous_rpow_const hα).continuousOn
    (fun _ hu => Real.hasDerivAt_rpow_const (.inl (hx.trans_lt hu.1).ne'))
  apply (div_le_iff₀ (sub_pos.mpr h)).mp
  rw [← he]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hx.trans hz.1.le) (hz.2.le.trans hy) (sub_nonneg.mpr ha.le)) hα

theorem increment (ha : 1 < α) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |max 0 x ^ α - max 0 y ^ α| ≤ price α R * |x-y| := by
  have e := abs_max_sub_max_le_max (0:ℝ) x 0 y
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (x-y))] at e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (price_nonneg ha ((abs_nonneg x).trans hx)))
  rcases le_total (max 0 y) (max 0 x) with h|h
  · exact pos_increment ha (le_max_left _ _) h
      (max_le ((abs_nonneg x).trans hx) ((le_abs_self x).trans hx))
  rw [abs_sub_comm, abs_sub_comm (max 0 x)]
  exact pos_increment ha (le_max_left _ _) h
    (max_le ((abs_nonneg y).trans hy) ((le_abs_self y).trans hy))

theorem kernel_peak (ht : 0 < t) (x : ℝ) :
    Real.sqrt t * heatKernel t x ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero ht x) (Real.sqrt_nonneg _)).trans ?_
  simp only [heatKernel, ite_eq_left ht, zero_pow (by decide : (2:ℕ) ≠ 0), neg_zero,
    zero_div, Real.exp_zero, mul_one, ← div_eq_mul_inv]
  apply (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr
  exact Real.sqrt_le_sqrt (le_mul_of_one_le_left ht.le (by linarith [Real.pi_gt_three]))

/-- Pointwise representative of the L¹ plus weighted uniform ball. -/
structure Slice (t R : ℝ) (f : ℝ → ℝ) : Prop where
  integrable : Integrable f
  bound : ∀ x, (∫ y, |f y|) + Real.sqrt t * |f x| ≤ R

structure Ball (h R : ℝ) (v : Field) : Prop where
  measurable : Measurable (Function.uncurry v)
  slice : ∀ t ∈ Ioc 0 h, Slice t R (v t)

theorem Slice.mass {f : ℝ → ℝ} (p : Slice t R f) :
    (∫ y, |f y|) ≤ R :=
  (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).trans (p.bound 0)

theorem Slice.point {f : ℝ → ℝ} (p : Slice t R f) (x : ℝ) :
    Real.sqrt t * |f x| ≤ R :=
  (le_add_of_nonneg_left (integral_nonneg (fun _ => abs_nonneg _))).trans (p.bound x)

theorem Slice.uniform {f : ℝ → ℝ} (p : Slice t R f) (ht : 0 < t) (x : ℝ) :
    |f x| ≤ R / Real.sqrt t := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr ht), mul_comm]
  exact p.point x

theorem heat_peak (μ : Start) (ht : 0 < t) (x : ℝ) :
    Real.sqrt t * heat μ t x ≤ μ.toMeasure.real univ := by
  unfold heat HeatStart.evolve
  rw [← integral_const_mul]
  simpa using integral_mono ((HeatStart.slice_integrable μ ht x).const_mul (Real.sqrt t))
    (integrable_const (μ:=μ.toMeasure) (1:ℝ)) (fun y => kernel_peak ht (x-y))

theorem heat_ball (μ : Start) (h : ℝ) : Ball h (2 * μ.toMeasure.real univ) (heat μ) := by
  refine ⟨joint_heat.sectionMeas μ, fun t ht => ⟨HeatStart.integrable μ ht.1, fun x => ?_⟩⟩
  simp only [heat, abs_of_nonneg (HeatStart.nonneg μ _ _), HeatStart.mass μ ht.1, two_mul]
  exact add_le_add le_rfl (heat_peak μ ht.1 x)

end Unified.Theory01.PowerHeat
