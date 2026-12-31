import Unified.ConvPair
import Unified.Duhamel
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Unified.Conv InnerProductSpace BoundedContinuousFunction
namespace Unified.Theory12.Terminal
open Conv

variable {T : ℝ≥0} {δ : ℝ} {f : ℝ →ᵇ ℝ}

theorem heat_square (hf : MemLp f 2 volume) (t : ℝ) :
    Integrable (fun x => Mild.heat f t x ^ 2) ∧
    (∫ x, Mild.heat f t x ^ 2) ≤ ∫ x, f x ^ 2 := by
  let γ := gaussianReal 0 1
  let g (p : ℝ × ℝ) := f (Real.sqrt t * p.1 + p.2) ^ 2
  have gm : Continuous g := by unfold g; fun_prop
  have norm (p) : ‖g p‖ = g p := Real.norm_of_nonneg (sq_nonneg _)
  have row (z : ℝ) : (∫ x, g (z,x)) = ∫ x, f x ^ 2 :=
    integral_add_left_eq_self (fun x => f x ^ 2) (Real.sqrt t * z)
  have gi : Integrable g (γ.prod volume) := by
    refine (integrable_prod_iff gm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards with z
      exact (hf.comp_measurePreserving
        (measurePreserving_add_left volume (Real.sqrt t * z))).integrable_sq
    simp_rw [norm,row]
    exact integrable_const _
  have bound (x : ℝ) : Mild.heat f t x ^ 2 ≤ ∫ z, g (z,x) ∂γ := by
    have j : MemLp (fun z => f (Real.sqrt t * z + x)) 2 γ :=
      MemLp.of_bound (by fun_prop) ‖f‖ (ae_of_all _ fun _ => f.norm_coe_le_norm _)
    exact (even_two.convexOn_pow (𝕜:=ℝ)).map_integral_le (by fun_prop)
      isClosed_univ (ae_of_all _ fun _ => trivial) (j.integrable (by norm_num)) j.integrable_sq
  have c : Continuous (Mild.heat f t) :=
    (Mild.heat_cont f).comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun x => Mild.heat f t x ^ 2) := by
    refine gi.integral_prod_right.mono' (c.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact bound x
  refine ⟨hi,(integral_mono hi gi.integral_prod_right bound).trans_eq ?_⟩
  rw [← integral_prod_symm _ gi,integral_prod _ gi]
  simp_rw [row]
  simp

abbrev strip (T : ℝ≥0) (δ : ℝ) := Ioo ((T:ℝ)-δ) (T:ℝ)
def testFn (T : ℝ≥0) (δ : ℝ) (f : ℝ →ᵇ ℝ) (z : ℝ × ℝ) :=
  if z.1 ∈ strip T δ then δ⁻¹ * Mild.heat f ((T:ℝ)-z.1) z.2 else 0

set_option maxHeartbeats 600000 in
theorem test_mem (T : ℝ≥0) (δ : ℝ) (hf : MemLp f 2 volume) :
    MemLp (testFn T δ f) 2 volume := by
  have a : Measurable (testFn T δ f) := Measurable.ite (measurable_fst (show MeasurableSet (strip T δ) from measurableSet_Ioo))
    (measurable_const.mul ((Mild.heat_cont f).measurable.comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd))) measurable_const
  rw [Measure.volume_eq_prod ℝ ℝ,memLp_two_iff_integrable_sq a.aestronglyMeasurable]
  refine (integrable_prod_iff (a.pow_const 2).aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards with s
    by_cases h : s ∈ strip T δ
    · simpa only [testFn,ite_eq_left h,mul_pow] using
        (heat_square hf ((T:ℝ)-s)).1.const_mul (δ⁻¹ ^ 2)
    simp [testFn,h]
  have b : Integrable ((strip T δ).indicator
      (fun _ => δ⁻¹ ^ 2 * ∫ x, f x ^ 2)) volume :=
    (integrableOn_const (by simp [strip])).integrable_indicator measurableSet_Ioo
  refine b.mono' (a.pow_const 2).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with s
  by_cases h : s ∈ strip T δ
  · simp only [testFn,ite_eq_left h,Real.norm_of_nonneg (sq_nonneg _),indicator_of_mem h]
    simp only [mul_pow,integral_const_mul]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (heat_square hf _).2 (sq_nonneg _)
  simp [testFn,h]

def probe (T : ℝ≥0) (δ : ℝ) (hf : MemLp f 2 volume) : Space :=
  (test_mem T δ hf).toLp _

theorem heat_kernel {t : ℝ} (ht : 0 < t) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    Mild.heat f t x = ∫ y, heatKernel t (x-y) * f y := by
  unfold Mild.heat
  rw [← HeatStart.kernel_scaling f ht x]
  apply integral_congr_ae
  filter_upwards with y
  rw [← neg_sub x y,heatKernel_neg]

end Unified.Theory12.Terminal
