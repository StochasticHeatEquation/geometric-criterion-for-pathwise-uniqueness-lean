import Unified.Theory14.Bias
import Unified.Poisson

open MeasureTheory ProbabilityTheory Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {d : ℕ} {M : Type*}

/-- Specialization to the project's stable marked random measure. All count
marginals and independence are supplied by the existing driver. -/
theorem marked_chain (D : MarkedPRM a P F) (S : Scheme d M) (start : State d)
    {l : ℝ} (hl : 0 < l) (x y : State d)
    (V : Ω → State d) (hV : Measurable V)
    (ℱ : Filtration ℕ m) (dim : ℕ → ℕ) (A : ∀ r, Fin (dim r) → Window a)
    (hd : ∀ r, Pairwise (fun i j => Disjoint (A r i).carrier (A r j).carrier))
    (hp : ∀ r i, intensity a (A r i).carrier ≠ 0)
    (he : ∀ r, ℱ r = MeasurableSpace.comap
      (countVec fun i => D.count (A r i)) inferInstance)
    (hgen : Measurable[⨆ r, ℱ r] V)
    (data : ∀ r i, InsertionLaw P (countVec fun j => D.count (A r j)) V S start i
      (intensity a (A r i).carrier).toNNReal) :
    (∫ ω, test l x (V ω) ∂P) * (∫ ω, test l y (V ω) ∂P) ≤
      ∫ ω, test l x (V ω) * test l y (V ω) ∂P :=
  poisson_chain_of_insertion S start hl x y hV ℱ dim (fun r i => D.count (A r i))
    (fun r i => D.measurable (A r i)) (fun r => D.disjoint _ (A r) (hd r)) he hgen
    (fun r i => (intensity a (A r i).carrier).toNNReal)
    (fun r i => ENNReal.toNNReal_pos (hp r i) (A r i).finite)
    (fun r i => D.law (A r i)) data

#print axioms marked_chain
end Unified.Theory14
