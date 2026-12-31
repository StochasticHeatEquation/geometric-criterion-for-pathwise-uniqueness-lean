import Unified.DotTakeover.G04Laplace.G04ForwardZeroIntegralR3
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 700000
namespace G04.Dual.Grid

/-- Final real comparison from finite nonnegative integrals and one
crossing budget; no subtraction involving ∞ occurs. -/
theorem finite_comparison_cancel {A₀ A₁ D F' gap dead tv : ℝ≥0∞}
    (hA₀ : A₀ ≠ ∞) (hA₁ : A₁ ≠ ∞) (hD : D ≠ ∞) (hF : F' ≠ ∞)
    (hg : gap ≠ ∞) (hd : dead ≠ ∞) (htv : tv ≠ ∞)
    (h₁ : A₀+D ≤ A₁+F'+dead+tv) (h₂ : A₁+F' ≤ A₀+D+tv)
    (hlo : D ≤ F') (hhi : F' ≤ D+gap) :
    |A₀.toReal-A₁.toReal| ≤ dead.toReal+gap.toReal+tv.toReal := by
  have h1 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hA₁,hF⟩,hd⟩,htv⟩) h₁
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hA₀,hD⟩,htv⟩) h₂
  have hlo' := ENNReal.toReal_mono hF hlo
  have hhi' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hD,hg⟩) hhi
  rw [ENNReal.toReal_add hA₀ hD,ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hA₁,hF⟩,hd⟩) htv,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hA₁,hF⟩) hd,ENNReal.toReal_add hA₁ hF] at h1
  rw [ENNReal.toReal_add hA₁ hF,ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hA₀,hD⟩) htv,
    ENNReal.toReal_add hA₀ hD] at h2
  rw [ENNReal.toReal_add hD hg] at hhi'
  exact abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a:=dead),ENNReal.toReal_nonneg (a:=gap)],by linarith⟩

end G04.Dual.Grid
#print axioms G04.Dual.Grid.finite_comparison_cancel
