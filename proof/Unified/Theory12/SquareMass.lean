import Unified.Theory12.ReadSpace

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

theorem square_mass {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {F : ℕ → α → ℝ} (hi : MemLp f 2 μ) (hj : ∀ n, MemLp (F n) 2 μ)
    (h : ∀ n x, 0 ≤ F n x * f x) (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hm : ∀ n, (∫ x, F n x ^ 2 ∂μ) ≤ ∫ x, f x ^ 2 ∂μ) :
    Tendsto (fun n => ∫ x, (F n x - f x)^2 ∂μ) atTop (𝓝 0) := by
  let g (n : ℕ) (x : α) := min (F n x * f x) (f x ^ 2)
  have hg (n : ℕ) : Integrable (g n) μ := ((hj n).integrable_mul hi).inf hi.integrable_sq
  have he : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => f x ^ 2)
      (Eventually.of_forall fun n => (hg n).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun x => ?_) hi.integrable_sq
      (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (show 0 ≤ g n x from le_min (h n x) (sq_nonneg _))]
      exact min_le_right _ _
    · have hh := ((hl x).mul_const (f x)).min (tendsto_const_nhds (x := f x ^ 2))
      rw [← sq,min_self] at hh
      exact hh
  have ha := ((tendsto_const_nhds (x := ∫ x, f x ^ 2 ∂μ)).sub he).const_mul 2
  rw [sub_self,mul_zero] at ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
    (fun n => integral_nonneg fun _ => sq_nonneg _) fun n => ?_
  have ht := (hj n).integrable_sq
  refine (integral_mono ((hj n).sub hi).integrable_sq
    ((ht.add hi.integrable_sq).sub ((hg n).const_mul 2)) ?_).trans ?_
  · intro x
    simp only [Pi.sub_apply,Pi.add_apply]
    linarith [show g n x ≤ F n x * f x from min_le_left _ _]
  · change (∫ x, (F n x ^ 2 + f x ^ 2) - 2 * g n x ∂μ) ≤ 2 * ((∫ x, f x ^ 2 ∂μ) - ∫ x, g n x ∂μ)
    rw [integral_sub (show Integrable (fun x => F n x ^ 2 + f x ^ 2) μ from ht.add hi.integrable_sq) ((hg n).const_mul 2),
      integral_add ht hi.integrable_sq, integral_const_mul]
    linarith [hm n]

theorem nonnegative_subseq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} (hi : ∀ n, Integrable (f n) μ) (hp : ∀ n x, 0 ≤ f n x)
    (hl : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ x ∂μ, Tendsto (fun n => f (s n) x) atTop (𝓝 0) := by
  have hh : TendstoInMeasure μ f atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have he := (ENNReal.continuous_ofReal.tendsto _).comp hl
    rw [ENNReal.ofReal_zero] at he
    refine he.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm (hi n).1,← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    simp only [Function.comp_apply,Real.norm_of_nonneg (hp n _)]
  exact hh.exists_seq_tendsto_ae

end Unified.Theory12
