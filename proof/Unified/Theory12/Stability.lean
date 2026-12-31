import Unified.Theory12.Damped

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

theorem dampCost_nonneg (T η : ℝ) : 0 ≤ dampCost T η :=
  integral_nonneg fun _ => mul_nonneg (weight_pos _ _).le (cap_nonneg _)

/-- Absorb a squared Lipschitz feedback term. The comparison hypothesis is the
integrated mild inequality before the kernel bound. E is the squared field
distance, R the error at the fixed input and b the emission difference. -/
theorem mild_stability {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {s y : α → ℝ} {b : ℕ → α → ℝ} {T C L : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hs : Measurable s) (hy : Measurable y)
    (hb : ∀ n, Measurable (b n)) (hi : ∀ n η, 0 ≤ η →
      Integrable (fun z => weight η (s z) * b n z ^ 2) μ)
    {E R : ℕ → ℝ → ℝ}
    (hnn : ∀ n η, 0 ≤ η → 0 ≤ E n η)
    (hw : ∀ n η, 0 ≤ η → weight η T * E n 0 ≤ E n η)
    (hr : ∀ η, 0 ≤ η → Tendsto (fun n => R n η) atTop (𝓝 0))
    (hl : ∀ n η, 0 ≤ η → (∫ z, weight η (s z) * b n z ^ 2 ∂μ) ≤ L * E n η)
    (hm : ∀ n η, 0 ≤ η → E n η ≤ R n η +
      C * ∫ p : ℝ × ℝ, weight η p.1 *
        ∫ z, (gridImpulse (n+1) T (s z) (y z) p * b n z)^2 ∂μ) :
    Tendsto (fun n => E n 0) atTop (𝓝 0) := by
  have ht := ((dampCost_limit hT).const_mul C).mul_const L
  rw [mul_zero, zero_mul] at ht
  obtain ⟨η,hη,hsmall⟩ := ((eventually_ge_atTop 0).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have hlim := ((hr η hη).const_mul 2).div_const (weight η T)
  rw [mul_zero,zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => hnn n _ le_rfl) fun n => ?_
  apply (le_div_iff₀ (weight_pos η T)).mpr
  rw [mul_comm]
  refine (hw n η hη).trans ?_
  have hk := (damped_estimate (Nat.succ_pos n) hT hη hs hy (hb n) (hi n η hη)).trans
    (mul_le_mul_of_nonneg_left (hl n η hη) (dampCost_nonneg T η))
  have he := (hm n η hη).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk hC))
  have hq := mul_le_mul_of_nonneg_right hsmall.le (hnn n η hη)
  nlinarith only [he, hq]

end Unified.Theory12
