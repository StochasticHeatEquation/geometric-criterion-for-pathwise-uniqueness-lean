import Unified.Local17.PhysicalPairAccess
import Unified.Local18.FiniteSites
import Unified.Local19.AtomicWeighted
import Unified.Theory08.AtomicZoom

open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Unified.Theory08
open Local17.Physical Theory03.Forward ZoomHeat

namespace AtomicAccess

theorem state_eq_focus (b k x : ℝ) (ν : FM) :
    state ν b k x = focus b k x ν := rfl

theorem box_eq (L : ℝ) : lateBox L = Local18.box L := by
  ext μ
  exact and_comm

/-- Same centre, same tolerance, including the wide Gaussian coordinate. -/
theorem test_set_eq {n : ℕ} (g : Fin n → ℝ → ℝ) (π : State) (δ : ℝ) :
    neighborhood g π δ = {μ : FM |
      |Gaussian.pair μ (heatKernel 128) - Gaussian.pair π.val (heatKernel 128)| < δ ∧
      ∀ i, |Gaussian.pair μ (g i) - Gaussian.pair π.val (g i)| < δ} := rfl

theorem target {m : ℕ} [Nonempty (Fin m)] (x : Fin m → ℝ) :
    ∃ η : FM, η.toMeasure = ∑ i, Measure.dirac (x i) ∧ η ≠ 0 := by
  let η : FM := ⟨∑ i, Measure.dirac (x i), inferInstance⟩
  have hη : η.toMeasure = ∑ i, Measure.dirac (x i) := rfl
  refine ⟨η,hη,?_⟩
  obtain ⟨i⟩ := ‹Nonempty (Fin m)›
  have hp := (heatKernel_pos zero_lt_one 0).trans_le (atom_self hη 1 i)
  intro e
  rw [e] at hp
  simp [HeatStart.evolve] at hp

end AtomicAccess
end Unified.Theory08
