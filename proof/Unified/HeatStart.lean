import SheTheorem.HeatKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
Heat evolution for arbitrary finite measures, including singular starts.
The zero value of the kernel at lag zero does not represent the initial measure.
-/
noncomputable section
open MeasureTheory SheTheorem Filter
open scoped Topology

namespace Unified.HeatStart

variable (μ : FiniteMeasure ℝ) {s t : ℝ}

def evolve (t x : ℝ) : ℝ := ∫ y, heatKernel t (x - y) ∂μ.toMeasure

theorem slice_integrable (ht : 0 < t) (x : ℝ) :
    Integrable (fun y ↦ heatKernel t (x - y)) μ.toMeasure := by
  refine (integrable_const (heatKernel t 0)).mono' ?_ ?_
  · exact ((continuous_heatKernel ht).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact heatKernel_le_at_zero ht _

theorem nonneg (t x : ℝ) : 0 ≤ evolve μ t x :=
  integral_nonneg fun _ ↦ heatKernel_nonneg _ _

theorem mono {ν : FiniteMeasure ℝ} (hle : μ.toMeasure ≤ ν.toMeasure)
    (ht : 0 < t) (x : ℝ) : evolve μ t x ≤ evolve ν t x :=
  integral_mono_measure hle (ae_of_all _ fun _ ↦ heatKernel_nonneg _ _)
    (slice_integrable ν ht x)

theorem product_integrable (ht : 0 < t) :
    Integrable (fun p : ℝ × ℝ ↦ heatKernel t (p.1 - p.2)) (volume.prod μ.toMeasure) := by
  refine (integrable_prod_iff' ((continuous_heatKernel ht).comp
    (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mpr ?_
  have hsym (x y : ℝ) : heatKernel t (x - y) = heatKernel t (y - x) := by
    rw [← neg_sub y x, heatKernel_neg]
  constructor
  · filter_upwards with y
    change Integrable (fun x ↦ heatKernel t (x - y))
    simpa only [hsym y] using integrable_heatKernel_sub ht y
  · have he (y : ℝ) : (∫ x, ‖heatKernel t (x - y)‖) = 1 := by
      simp only [Real.norm_of_nonneg (heatKernel_nonneg _ _), ← hsym y, integral_heatKernel_sub ht]
    change Integrable (fun y : ℝ ↦ ∫ x, ‖heatKernel t (x - y)‖) μ.toMeasure
    simp_rw [he]
    exact integrable_const _

theorem integrable (ht : 0 < t) : Integrable (evolve μ t) :=
  (product_integrable μ ht).integral_prod_left

theorem mass (ht : 0 < t) : (∫ x, evolve μ t x) = μ.toMeasure.real Set.univ := by
  unfold evolve
  rw [integral_integral_swap (f := fun x y ↦ heatKernel t (x - y)) (product_integrable μ ht)]
  have he (y : ℝ) : (∫ x, heatKernel t (x - y)) = 1 := by
    have hsym (x : ℝ) : heatKernel t (y - x) = heatKernel t (x - y) := by
      rw [← neg_sub x y, heatKernel_neg]
    simpa only [hsym] using integral_heatKernel_sub ht y
  simp [he, integral_const]

theorem semigroup (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    (∫ y, heatKernel s (x - y) * evolve μ t y) = evolve μ (s + t) x := by
  have hi : Integrable (fun p : ℝ × ℝ ↦ heatKernel s (x - p.1) * heatKernel t (p.1 - p.2))
      (volume.prod μ.toMeasure) := by
    refine ((product_integrable μ ht).const_mul (heatKernel s 0)).mono' ?_ ?_
    · exact (((continuous_heatKernel hs).comp (continuous_const.sub continuous_fst)).mul
        ((continuous_heatKernel ht).comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))]
      exact mul_le_mul_of_nonneg_right (heatKernel_le_at_zero hs _) (heatKernel_nonneg _ _)
  unfold evolve
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun y z ↦ heatKernel s (x - y) * heatKernel t (y - z)) hi]
  simp_rw [integral_heatKernel_mul_heatKernel hs ht]

theorem joint_continuous (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ evolve μ p.1 p.2) (t, x) := by
  have hp : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,x), t / 2 < p.1 :=
    continuousAt_fst.eventually (lt_mem_nhds (half_lt_self ht))
  have hhalf := half_pos ht
  refine continuousAt_of_dominated (F := fun p : ℝ × ℝ ↦ fun y ↦ heatKernel p.1 (p.2 - y))
    (bound := fun _ ↦ heatKernel (t / 2) 0) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hp] with p hp'
    exact (slice_integrable μ (hhalf.trans hp') p.2).aestronglyMeasurable
  · filter_upwards [hp] with p hp'
    filter_upwards with y
    have ht' := hhalf.trans hp'
    rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    apply (heatKernel_le_at_zero ht' _).trans
    simp only [heatKernel, ite_eq_left ht', ite_eq_left hhalf, zero_pow (by decide : 2 ≠ 0),
      neg_zero, zero_div, Real.exp_zero, mul_one]
    apply inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hp'.le (by positivity))
  · filter_upwards with y
    apply ContinuousAt.congr (f := fun p : ℝ × ℝ ↦
      (Real.sqrt (2 * Real.pi * p.1))⁻¹ * Real.exp (-((p.2-y)^2) / (2*p.1)))
    · fun_prop (disch := positivity)
    · filter_upwards [hp] with p hp'
      simp [heatKernel, hhalf.trans hp']

end Unified.HeatStart
