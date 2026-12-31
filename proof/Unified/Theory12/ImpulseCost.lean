import Unified.Theory12.Stability
import Unified.Theory12.Transfer

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {s y b : α → ℝ}
    {T η : ℝ}

def freeImpulse (T s y : ℝ) (p : ℝ × ℝ) :=
  (slab T).indicator (fun q => heatKernel q.1 (q.2-y)) (p + (-s,0))

theorem impulse_difference (n : ℕ) (T s y : ℝ) (p : ℝ × ℝ) :
    gridImpulse n T s y p - freeImpulse T s y p = impulse n T s y p := by
  unfold gridImpulse freeImpulse impulse Set.indicator err
  split <;> simp

theorem impulse_converges (T s y : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun n => gridImpulse n T s y p) atTop (𝓝 (freeImpulse T s y p)) := by
  unfold gridImpulse freeImpulse Set.indicator
  split
  · next h =>
      have ht : 0 < (p + (-s, (0:ℝ))).1 := h.1.1
      simpa only [heatKernel, ite_eq_left ht] using
        killed_pointwise ht (p + (-s,(0:ℝ))).2 y
  · exact tendsto_const_nhds

set_option maxHeartbeats 600000 in
omit [SFinite μ] in
theorem grid_square {n : ℕ} (hn : 0 < n) (hT : 0 < T) (hη : 0 ≤ η)
    (hs : Measurable s) (hy : Measurable y) (hb : Measurable b)
    (hi : Integrable (fun z => weight η (s z) * b z ^ 2) μ) :
    Integrable (fun z : α × ℝ × ℝ => damped n T η (s z.1) (y z.1) (b z.1) z.2)
      (μ.prod volume) := by
  have hm := (damped_meas n T η hs hy hb).stronglyMeasurable
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun z => (damped_row hn hT hη (s z) (y z) (b z)).1, ?_⟩
  simp only [Real.norm_of_nonneg (damped_nonneg _ _ _ _ _ _ _)]
  refine (hi.const_mul (dampCost T η)).mono' hm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (integral_nonneg (damped_nonneg n T η (s z) (y z) (b z)))]
  exact (damped_row hn hT hη (s z) (y z) (b z)).2

theorem grid_row_integrable {n : ℕ} (hn : 0 < n) (hT : 0 < T) (hη : 0 ≤ η)
    (hs : Measurable s) (hy : Measurable y) (hb : Measurable b)
    (hi : Integrable (fun z => weight η (s z) * b z ^ 2) μ) :
    Integrable (fun p : ℝ × ℝ => weight η p.1 *
      ∫ z, (gridImpulse n T (s z) (y z) p * b z)^2 ∂μ) := by
  have ha := (grid_square hn hT hη hs hy hb hi).integral_prod_right
  simp only [damped, integral_const_mul] at ha
  exact ha

theorem free_cost (hT : 0 < T) (hη : 0 ≤ η)
    (hs : Measurable s) (hy : Measurable y) (hb : Measurable b)
    (hi : Integrable (fun z => weight η (s z) * b z ^ 2) μ) :
    Integrable (fun p : ℝ × ℝ => weight η p.1 *
      ∫ z, (freeImpulse T (s z) (y z) p * b z)^2 ∂μ) ∧
    (∫ p : ℝ × ℝ, weight η p.1 * ∫ z, (freeImpulse T (s z) (y z) p * b z)^2 ∂μ) ≤
      dampCost T η * ∫ z, weight η (s z) * b z ^ 2 ∂μ := by
  let G (z : α × ℝ × ℝ) := weight η z.2.1 * (freeImpulse T (s z.1) (y z.1) z.2 * b z.1)^2
  have hc (n : ℕ) := grid_square (Nat.succ_pos n) hT hη hs hy hb hi
  have hl : Integrable G (μ.prod volume) ∧
      (∫ z, G z ∂μ.prod volume) ≤ dampCost T η * ∫ z, weight η (s z) * b z ^ 2 ∂μ := by
    refine fatou_bound hc (fun _ => ae_of_all _ fun _ => damped_nonneg _ _ _ _ _ _ _)
      (ae_of_all _ fun z => ?_) tendsto_const_nhds (Eventually.of_forall fun n => ?_)
    · exact ((((impulse_converges T (s z.1) (y z.1) z.2).comp
        (tendsto_add_atTop_nat 1)).mul_const (b z.1)).pow 2).const_mul (weight η z.2.1)
    · rw [integral_prod_symm _ (hc n)]
      simp only [damped, integral_const_mul]
      exact damped_estimate (Nat.succ_pos n) hT hη hs hy hb hi
  have hu := hl.1.integral_prod_right
  have he := hl.2
  rw [integral_prod_symm _ hl.1] at he
  simp only [G, integral_const_mul] at hu he
  exact ⟨hu,he⟩

end Unified.Theory12
