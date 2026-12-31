import Unified.DotTakeover.FiniteEvolution.FiniteEvolutionExact
import Actual.WeakExistence
open MeasureTheory Set Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Takeover
open Stable Limit Driven PathSpace Tight Slice
theorem finite_evolution_gaussian_canonical {k N : ℕ} {γ : ℝ} (hk : 0 < k) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (M : Fin N → FiniteMeasure ℝ) :
    let D := madeDriver auxiliaryIndex
    let L := atomic auxiliaryIndex hk
    select L (intensity auxiliaryIndex) =
      ((volume : Measure ℝ).comap NNReal.toReal).prod
        (volume.prod (ENNReal.ofReal (2*(k:ℝ)^2) • Measure.dirac (1/(k:ℝ)))) ∧
    ∃ (u : Fin N → Paths.Field (Source auxiliaryIndex)) (Y : Fin N → Paths.Process (Source auxiliaryIndex)),
      (∀ i, u i = stage D L (M i) (.power (α:=2)) hk (white_range hg hg') ∧
        Y i = finitePath D L (M i) (.power (α:=2)) hk (white_range hg hg') ∧
        FiniteEvolutionData (γ:=γ) D L (M i) (.power (α:=2)) hk (u i) (Y i)) ∧
      ∀ᵐ ω ∂sourceLaw auxiliaryIndex, ∀ i j, (M i).toMeasure ≤ (M j).toMeasure →
        ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, u i t ω x ≤ u j t ω x := by
  exact finite_evolution_gaussian (madeDriver auxiliaryIndex) hk hg hg' M

theorem finite_evolution_stable_canonical (δ : Index) {k N : ℕ} {γ : ℝ} (hk : 0 < k) (hg : 1/δ.val ≤ γ) (hg' : γ < 1)
    (M : Fin N → FiniteMeasure ℝ) :
    let D := madeDriver δ
    let L := truncated δ hk
    select L (intensity δ) =
      (intensity δ).restrict (univ ×ˢ univ ×ˢ Icc (1/(k:ℝ)) (k:ℝ)) ∧
    ∃ (u : Fin N → Paths.Field (Source δ)) (Y : Fin N → Paths.Process (Source δ)),
      (∀ i, u i = stage D L (M i) (.power (α:=δ.val)) hk (stable_range δ hg hg') ∧
        Y i = finitePath D L (M i) (.power (α:=δ.val)) hk (stable_range δ hg hg') ∧
        FiniteEvolutionData (γ:=γ) D L (M i) (.power (α:=δ.val)) hk (u i) (Y i)) ∧
      ∀ᵐ ω ∂sourceLaw δ, ∀ i j, (M i).toMeasure ≤ (M j).toMeasure →
        ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, u i t ω x ≤ u j t ω x := by
  exact finite_evolution_stable (madeDriver δ) hk hg hg' M

#print axioms finite_evolution_gaussian_canonical
#print axioms finite_evolution_stable_canonical
end SHEClosed.Actual.Takeover
