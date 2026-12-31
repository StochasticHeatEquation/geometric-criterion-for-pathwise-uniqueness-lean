import Unified.Theory05.WalshStopped
import SheTheorem.WalshBracket

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)

/-- Concrete instance against the isolated, version-pinned Walsh library. -/
theorem scalar : Scalar W where
  agree p l s g t := stopped_localIntegral_ae W p l s g t
  stopped p l s g := stopped_localIntegral_martingales W p l s g

include W in
theorem projected_energy {H : Fin d → Field Ω} (hp : ∀ i, PredictableField F (H i))
    (hl : ∀ i, LocallySquareIntegrable P (H i)) (c : Fin d → ℝ) :
    IsStronglyPredictable F (energy (mix H c)) ∧
      ∀ᵐ ω ∂P, (∀ t, energy (mix H c) t ω = gramPath H c c t ω) ∧
        Monotone (fun t => gramPath H c c t ω) ∧ Continuous (fun t => gramPath H c c t ω) := by
  obtain ⟨_,hp',hr,_⟩ := localIntegral_bracket W (pred_mix hp c) (local_mix hp hl c)
  refine ⟨hp',?_⟩
  filter_upwards [hr,energy_gram hp hl c] with ω h he
  refine ⟨he,?_⟩
  simp_rw [← he]
  exact ⟨h.1,h.2.1⟩

#check scalar
#print axioms scalar
#check projected_energy
#print axioms projected_energy
end Theory05.Walsh
