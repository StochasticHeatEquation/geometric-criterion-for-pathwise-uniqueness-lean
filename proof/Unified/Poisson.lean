import Unified.Stable
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Process.Filtration

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
abbrev Point := ℝ≥0 × ℝ × ℝ

structure Window (a : Index) where
  carrier : Set Point
  measurable : MeasurableSet carrier
  finite : intensity a carrier ≠ ∞

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω]

@[instance_reducible] def futureCounts (count : Window a → Ω → ℕ) (s : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ A : {B : Window a // ∀ p ∈ B.carrier, s < p.1},
    MeasurableSpace.comap (count A.val) inferInstance

/-- A specification, with a countably additive random measure and natural-valued
versions on finite-intensity sets. The future σ-field includes joint observations. -/
structure MarkedPRM (a : Index) (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) where
  N : Ω → Measure Point
  eval : ∀ B, MeasurableSet B → Measurable (fun ω => N ω B)
  count : Window a → Ω → ℕ
  measurable : ∀ A, Measurable (count A)
  version : ∀ A, ∀ᵐ ω ∂P, N ω A.carrier = (count A ω : ℝ≥0∞)
  law : ∀ A, P.map (count A) = poissonMeasure (intensity a A.carrier).toNNReal
  disjoint : ∀ (n : ℕ) (A : Fin n → Window a),
    Pairwise (fun i j => Disjoint (A i).carrier (A j).carrier) →
    iIndepFun (fun i => count (A i)) P
  past : ∀ t A, (∀ p ∈ A.carrier, p.1 ≤ t) → Measurable[F t] (count A)
  future : ∀ t, Indep (F t) (futureCounts count t) P

namespace MarkedPRM
variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (D : MarkedPRM a P F)

def compensated (A : Window a) (ω : Ω) : ℝ :=
  D.count A ω - (intensity a).real A.carrier

theorem void_probability (A : Window a) :
    P {ω | D.count A ω = 0} = ENNReal.ofReal (Real.exp (-(intensity a).real A.carrier)) := by
  have h := Measure.map_apply (μ := P) (D.measurable A) (measurableSet_singleton 0)
  rw [D.law, poissonMeasure_singleton] at h
  simpa [measureReal_def, ENNReal.toReal, Set.preimage] using h.symm

theorem compensated_indep {s : ℝ≥0} {Z : Ω → ℝ} (hZ : Measurable[F s] Z)
    (A : Window a) (hA : ∀ p ∈ A.carrier, s < p.1) :
    IndepFun Z (D.compensated A) P := by
  have hi : IndepFun Z (D.count A) P :=
    indep_of_indep_of_le (D.future s) hZ.comap_le
      (le_iSup (fun B : {B : Window a // ∀ p ∈ B.carrier, s < p.1} =>
        MeasurableSpace.comap (D.count B.val) inferInstance) ⟨A,hA⟩)
  exact hi.comp measurable_id (show Measurable (fun n : ℕ => (n : ℝ) -
    (intensity a).real A.carrier) from .of_discrete)
end MarkedPRM
end Unified.Stable
