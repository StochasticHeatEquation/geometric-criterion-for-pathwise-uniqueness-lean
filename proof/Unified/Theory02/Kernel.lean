import Unified.Theory02.Gaussian
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Unified.Theory02

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℝ} {l : ℝ} {K : ℝ → E}

set_option maxHeartbeats 1000000 in
theorem kernel_continuous (rep : ∀ x y, ⟪K x,K y⟫_ℝ = exp (-l * |x-y|)) :
    Continuous K := by
  have sqnorm (x : ℝ) : ‖K x‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, rep]
    simp
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have eq : (fun y => dist (K y) (K x)) =
      (fun y => √(1 - 2 * exp (-l * |y-x|) + 1)) := by
    funext y
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (K y - K x)), norm_sub_sq_real,
      sqnorm, sqnorm, rep]
  have h : Continuous (fun y => dist (K y) (K x)) := by
    rw [eq]
    fun_prop
  simpa only [dist_self] using h.tendsto x

theorem kernel_integrable [IsFiniteMeasure μ]
    (rep : ∀ x y, ⟪K x,K y⟫_ℝ = exp (-l * |x-y|)) : Integrable K μ := by
  refine (integrable_const (1:ℝ)).mono' (kernel_continuous rep).aestronglyMeasurable ?_
  filter_upwards with x
  have h : ‖K x‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, rep]
    simp
  nlinarith

variable [CompleteSpace E]

theorem average (h : Integrable K μ) (p : E) :
    ⟪p, ∫ x, K x ∂μ⟫_ℝ = ∫ x, ⟪p,K x⟫_ℝ ∂μ :=
  ((innerSL ℝ p).integral_comp_comm h).symm

def energy (l : ℝ) (μ : Measure ℝ) :=
  ∫ x, ∫ y, exp (-l * |x-y|) ∂μ ∂μ

theorem average_norm (h : Integrable K μ)
    (rep : ∀ x y, ⟪K x,K y⟫_ℝ = exp (-l * |x-y|)) :
    ‖∫ x, K x ∂μ‖^2 = energy l μ := by
  rw [← real_inner_self_eq_norm_sq, average h]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_comm (K x), average h]
  simp only [rep]

theorem kernel_projection [IsFiniteMeasure μ]
    (rep : ∀ x y, ⟪K x,K y⟫_ℝ = exp (-l * |x-y|))
    {p q : E} (hg : ∀ x, ⟪p,K x⟫_ℝ = test 0 x)
    (ht : ∀ x, ⟪q,K x⟫_ℝ = test 2 x)
    (hm : Entries (kernel l) p q) (a b : ℝ) :
    2*(a*(∫ x, test 0 x ∂μ) + b*(∫ x, test 2 x ∂μ)) -
      (kernel l).q a b - energy l μ ≤ 0 := by
  have h : Integrable K μ := kernel_integrable rep
  apply projection hm _ _ (average_norm h rep)
  · rw [average h]; simp only [hg]
  · rw [average h]; simp only [ht]

#print axioms average_norm
#print axioms kernel_projection
end Unified.Theory02
