import Unified.Theory14.Cylinder
import Unified.Theory14.Bias

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14

variable {Ω X : Type} [m : MeasurableSpace Ω] [MeasurableSpace X]
    {Z : Type*} [mz : MeasurableSpace Z] {M : Type*} {n d : ℕ}

/-- Build the insertion experiment by adjoining an independent point of law ρ.
The input concerns only cylinder probabilities, before any terminal test. -/
def from_cylinders (P : Measure Ω) [IsProbabilityMeasure P]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (K : Ω → Fin n → ℕ) (hK : Measurable K)
    (old : Ω → Z) (new : Ω × X → Z) (ho : Measurable old) (hn : Measurable new)
    (terminal : Z → State d) (ht : Measurable terminal)
    (S : Scheme d M) (start : State d) (i : Fin n) (r : ℝ≥0) (hr : 0 < r)
    (C : Set (Set Z)) (gen : mz = MeasurableSpace.generateFrom C)
    (pi : IsPiSystem C) (top : univ ∈ C)
    (cells : ∀ k B, B ∈ C → CellEvidence
      (((P.restrict (K ⁻¹' {k + Pi.single i 1})).map old).real B)
      ((((P.prod ρ).restrict ((K ∘ Prod.fst) ⁻¹' {k})).map new).real B) (k i + 1) r)
    (joint : ∀ᵐ p ∂P.prod ρ, ∃ (es : List (Scheme.Event d M)) (tail : State d →o State d),
      terminal (old p.1) = tail (S.run false start es) ∧
      terminal (new p) = tail (S.run true start es)) :
    InsertionLaw P K (terminal ∘ old) S start i r where
  Ξ := Ω × X
  space := inferInstance
  Q := P.prod ρ
  prob := inferInstance
  oldCount := K ∘ Prod.fst
  old := terminal ∘ old ∘ Prod.fst
  new := terminal ∘ new
  mo := ht.comp (ho.comp measurable_fst)
  mn := ht.comp hn
  original k B hb := by
    have hm := (hK (measurableSet_singleton k)).inter ((ht.comp ho) hb)
    have h := Measure.map_apply (μ := P.prod ρ) measurable_fst hm
    rw [Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h.symm
  inserted k B hb := by
    have h := cylinder_density _ _ C gen pi top _ hr (cells k)
    have e := congrArg (fun μ : Measure Z => μ (terminal ⁻¹' B)) h
    rw [smul_apply, smul_eq_mul, Measure.map_apply hn (ht hb), Measure.map_apply ho (ht hb),
      Measure.restrict_apply (hn (ht hb)), Measure.restrict_apply (ho (ht hb)),
      inter_comm, inter_comm (old ⁻¹' (terminal ⁻¹' B)), Nat.cast_add, Nat.cast_one] at e
    exact e
  joint := joint

#print axioms from_cylinders
end Unified.Theory14
