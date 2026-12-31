import Unified.Theory12.Weighted
import Unified.Theory12.Common

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

def gridImpulse (n : ℕ) (T s y : ℝ) (p : ℝ × ℝ) :=
  (slab T).indicator (fun q => density (box n) n q.1 q.2 y) (p + (-s,0))

def damped (n : ℕ) (T η s y b : ℝ) (p : ℝ × ℝ) :=
  weight η p.1 * (gridImpulse n T s y p * b)^2

theorem damped_nonneg (n : ℕ) (T η s y b : ℝ) (p : ℝ × ℝ) :
    0 ≤ damped n T η s y b p := mul_nonneg (weight_pos _ _).le (sq_nonneg _)

theorem damped_eq (n : ℕ) (T η s y b : ℝ) :
    damped n T η s y b = fun p =>
      (slab T).indicator (weightedSquare n η y) (p + (-s,0)) * (weight η s * b^2) := by
  ext p
  unfold damped gridImpulse Set.indicator weightedSquare
  split
  · simp only [Prod.fst_add, Prod.snd_add, add_zero, weight, mul_pow]
    rw [show -(η * p.1) = -(η * (p.1 + -s)) + -(η*s) by ring, Real.exp_add]
    ring
  · simp

theorem damped_row {n : ℕ} (hn : 0 < n) {T η : ℝ} (hT : 0 < T) (hη : 0 ≤ η) (s y b : ℝ) :
    Integrable (damped n T η s y b) ∧
      (∫ p, damped n T η s y b p) ≤ dampCost T η * (weight η s * b^2) := by
  rw [damped_eq]
  obtain ⟨hi,hb⟩ := weightedLag hn hT hη y
  constructor
  · exact ((measurePreserving_add_right volume (-s,0)).integrable_comp_of_integrable hi).mul_const _
  · rw [integral_mul_const, integral_add_right_eq_self]
    exact mul_le_mul_of_nonneg_right hb (mul_nonneg (weight_pos _ _).le (sq_nonneg _))

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {s y b : α → ℝ}

theorem damped_meas (n : ℕ) (T η : ℝ) (hs : Measurable s) (hy : Measurable y) (hb : Measurable b) :
    Measurable (fun z : α × ℝ × ℝ => damped n T η (s z.1) (y z.1) (b z.1) z.2) := by
  have hq : Measurable (fun z : α × ℝ × ℝ => z.2 + (-s z.1, (0:ℝ))) :=
    measurable_snd.add ((hs.comp measurable_fst).neg.prodMk measurable_const)
  have hi : Measurable (fun z : α × ℝ × ℝ => gridImpulse n T (s z.1) (y z.1) z.2) := by
    unfold gridImpulse Set.indicator
    exact Measurable.ite (hq (slab_measurable T)) (density_joint n hq.fst hq.snd
      (hy.comp measurable_fst)) measurable_const
  exact (show Measurable (fun z : α × ℝ × ℝ => weight η z.2.1) by unfold weight; fun_prop).mul
    ((hi.mul (hb.comp measurable_fst)).pow_const 2)

set_option maxHeartbeats 650000 in
theorem damped_estimate {n : ℕ} (hn : 0 < n) {T η : ℝ} (hT : 0 < T) (hη : 0 ≤ η)
    (hs : Measurable s) (hy : Measurable y) (hb : Measurable b)
    (hi : Integrable (fun z => weight η (s z) * b z ^ 2) μ) :
    (∫ p : ℝ × ℝ, weight η p.1 * ∫ z, (gridImpulse n T (s z) (y z) p * b z)^2 ∂μ) ≤
      dampCost T η * ∫ z, weight η (s z) * b z ^ 2 ∂μ := by
  have hm := (damped_meas n T η hs hy hb).stronglyMeasurable
  have hj : Integrable (fun z => ∫ p, damped n T η (s z) (y z) (b z) p) μ := by
    refine (hi.const_mul (dampCost T η)).mono' hm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (integral_nonneg (damped_nonneg n T η (s z) (y z) (b z)))]
    exact (damped_row hn hT hη (s z) (y z) (b z)).2
  have hh : Integrable (fun z : α × ℝ × ℝ => damped n T η (s z.1) (y z.1) (b z.1) z.2)
      (μ.prod volume) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z => (damped_row hn hT hη (s z) (y z) (b z)).1, ?_⟩
    simp only [Real.norm_of_nonneg (damped_nonneg _ _ _ _ _ _ _)]
    exact hj
  have eq := integral_integral_swap (f := fun z p => damped n T η (s z) (y z) (b z) p) hh
  rw [← integral_const_mul]
  refine le_trans (le_of_eq ?_) (integral_mono hj (hi.const_mul (dampCost T η))
    (fun z => (damped_row hn hT hη (s z) (y z) (b z)).2))
  rw [eq]
  simp only [damped, integral_const_mul]

theorem damped_difference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Submodule ℝ (Lp ℝ 2 μ)} (J : S →ₗᵢ[ℝ] Lp ℝ 2 P)
    {n : ℕ} (hn : 0 < n) {T η : ℝ} (hT : 0 < T) (hη : 0 ≤ η)
    (hs : Measurable s) (hy : Measurable y) {f g : α → ℝ}
    (hb : Measurable (fun z => f z - g z))
    (hi : Integrable (fun z => weight η (s z) * (f z - g z) ^ 2) μ)
    (X Y : ℝ × ℝ → Lp ℝ 2 P)
    (hx : ∀ᵐ p ∂volume, ∃ hf : MemLp (fun z => gridImpulse n T (s z) (y z) p * f z) 2 μ,
      ∃ hs : hf.toLp _ ∈ S, X p = J ⟨hf.toLp _,hs⟩)
    (hy' : ∀ᵐ p ∂volume, ∃ hg : MemLp (fun z => gridImpulse n T (s z) (y z) p * g z) 2 μ,
      ∃ hs : hg.toLp _ ∈ S, Y p = J ⟨hg.toLp _,hs⟩) :
    (∫ p, weight η p.1 * ‖X p - Y p‖ ^ 2) ≤
      dampCost T η * ∫ z, weight η (s z) * (f z - g z) ^ 2 ∂μ := by
  refine le_trans (le_of_eq ?_) (damped_estimate hn hT hη hs hy hb hi)
  apply integral_congr_ae
  filter_upwards [hx,hy'] with p hp hq
  obtain ⟨hf,hsf,he⟩ := hp
  obtain ⟨hg,hsg,he'⟩ := hq
  rw [he,he', common_sq]
  simp only [mul_sub]

end Unified.Theory12
