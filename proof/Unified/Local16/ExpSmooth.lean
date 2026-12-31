import Unified.Local16.ExpBounds

open MeasureTheory Set Filter Topology Unified.Stable Unified.Local16.WeakTime SheTheorem
open scoped NNReal ContDiff
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {c : Control a} {T : ℝ≥0} {d b L : ℝ} {g : ℝ → ℝ}

theorem Profile.regular (h : Profile c d b L g) (hd : 0 < d) (hT : (T:ℝ) ≤ c.δ) :
    ∃ B, Smooth T (c.expTest g) (c.expDt g) B := by
  let B := jetCost c.K L b * heatKernel (d/3) 0
  have hb : 0 ≤ B := mul_nonneg (jetCost_nn _ h.Lnn h.bnn) (heatKernel_nonneg _ _)
  have hk := (abs_nonneg _).trans (c.bounded 0)
  have hδ := c.duration
  have h₀ := h.smoothA.continuous
  have h₁ := (h.smoothA.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  have h₂ := (h₁.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  have f₀ := h.smooth.continuous
  have f₁ := (h.smooth.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  have f₂ := (f₁.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  have a₁ := h₁.continuous
  have a₂ := h₂.continuous
  have g₁ := f₁.continuous
  have g₂ := f₂.continuous
  have hm : Continuous (Function.uncurry c.multiplier) := by
    unfold Function.uncurry multiplier phase
    fun_prop
  have hp : Continuous (fun z : ℝ × ℝ => c.phase z.1) := by unfold phase; fun_prop
  have hm₁ : Continuous (fun z : ℝ × ℝ => deriv (c.multiplier z.1) z.2) := by
    simp_rw [h.first_mult]
    exact hm.mul (hp.mul (a₁.comp continuous_snd))
  have hm₂ : Continuous (fun z : ℝ × ℝ => deriv (deriv (c.multiplier z.1)) z.2) := by
    simp_rw [h.second_mult]
    exact ((hm.mul (hp.mul (a₁.comp continuous_snd))).mul (hp.mul (a₁.comp continuous_snd))).add
      (hm.mul (hp.mul (a₂.comp continuous_snd)))
  have hv : Continuous (Function.uncurry (c.expTest g)) := hm.mul (f₀.comp continuous_snd)
  refine ⟨B + c.K / c.δ * B, by positivity,fun s => (h.mult_smooth s).mul h.smooth,
    hv.measurable,hv.continuousOn,?_,?_,?_,fun s _ => c.expTest_dt g s,?_⟩
  · simp_rw [h.first_test]
    exact ((hm₁.mul (f₀.comp continuous_snd)).add (hm.mul (g₁.comp continuous_snd))).continuousOn
  · unfold Function.uncurry
    simp_rw [h.second_test]
    exact (((hm₂.mul (f₀.comp continuous_snd)).add (hm₁.mul (g₁.comp continuous_snd))).add
      ((hm₁.mul (g₁.comp continuous_snd)).add (hm.mul (g₂.comp continuous_snd)))).continuousOn
  · exact (((h₀.comp continuous_snd).div_const c.δ).neg.mul hv).continuousOn
  · intro s hs x
    have hi := (h.jet (show s ∈ Icc 0 c.δ from ⟨hs.1,hs.2.trans hT⟩) x).trans
      (mul_le_mul_of_nonneg_left (heatKernel_le_at_zero (by positivity) x) (jetCost_nn _ h.Lnn h.bnn))
    have h₃ : |c.expTest g s x| ≤ B := (le_add_of_nonneg_right (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans hi)
    have ht : B ≤ B + c.K / c.δ * B := le_add_of_nonneg_right (by positivity)
    refine ⟨h₃.trans ht,le_trans ?_ ht,le_trans ?_ ht,?_⟩
    · exact (le_add_of_nonneg_left (abs_nonneg _)).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans hi)
    · exact (le_add_of_nonneg_left (by positivity)).trans hi
    · rw [expDt,abs_mul,abs_neg,abs_div,abs_of_pos hδ]
      exact (mul_le_mul (div_le_div_of_nonneg_right (c.bounded x) hδ.le) h₃
        (abs_nonneg _) (by positivity)).trans (le_add_of_nonneg_left hb)

end Unified.Local16.Control
