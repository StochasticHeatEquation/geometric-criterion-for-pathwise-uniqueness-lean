import Actual.OrderFailure
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Inclusion
open SheTheorem Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} {G : Filtration ℝ≥0 l} {p : Λ → Ω}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {δ : Index} {H : ℝ≥0 → Ω → ℝ → ℝ}
open Tight.Series TopologicalSpace
attribute [local instance] Slice.measure_borel Slice.measure_countable
variable {Y : Paths.Process Ω} {v : Paths.Field Ω} {ν : FiniteMeasure ℝ}
open PathSpace
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM δ P F} {W : WhiteNoise P F}

theorem stable_alternative_scheme {I : Type} [Countable I] [Nonempty I]
    {M : I → FiniteMeasure ℝ} {A : I → Paths.Process Ω} {w : I → Paths.Field Ω} {b : Scheme δ.val}
    (ha : ∀ i, MarkedPath D b γ (M i) (A i) (w i)) :
    ∃ (Q : Measure (Ω × Bundle I)) (_ : IsProbabilityMeasure Q)
      (B : MarkedPRM δ (enlarged Q) (jointFiltration Q F))
      (C : I → Paths.Process (Enlarged Q)) (v : I → Paths.Field (Enlarged Q)),
      Retains P F (enlarged Q) (jointFiltration Q F) (old Q) ∧
      B.N = D.N ∘ old Q ∧ (∀ A, B.count A = D.count A ∘ old Q) ∧
      (∀ i, MarkedPath B b γ (M i) (process (old Q) (A i)) (field (old Q) (w i))) ∧
      (∀ i, MarkedPath B b γ (M i) (C i) (v i)) ∧
      (∀ᵐ z ∂enlarged Q, OrderedPaths M C z) ∧
      ((∀ᵐ ω ∂P, OrderedPaths M A ω) ∨
        ∃ i n, 0 < denseSeq ℝ≥0 n ∧
          0 < enlarged Q {z | A i (denseSeq ℝ≥0 n) (old Q z) ≠ C i (denseSeq ℝ≥0 n) z}) := by
  obtain ⟨Q,hQ,B,C,v,hr,he,hc,ha',hv,ho⟩ := stable_coexists_scheme ha
  exact ⟨Q,hQ,B,C,v,hr,he,hc,ha',hv,ho,ordered_or_different hr
    (fun i => (ha i).data) (fun i => (hv i).data) ho⟩

theorem gaussian_alternative_scheme {I : Type} [Countable I] [Nonempty I]
    {M : I → FiniteMeasure ℝ} {A : I → Paths.Process Ω} {w : I → Paths.Field Ω} {b : Scheme 2}
    (ha : ∀ i, WhitePath W b γ (M i) (A i) (w i)) :
    ∃ (Q : Measure (Ω × Bundle I)) (_ : IsProbabilityMeasure Q)
      (V : WhiteNoise (enlarged Q) (jointFiltration Q F))
      (C : I → Paths.Process (Enlarged Q)) (v : I → Paths.Field (Enlarged Q)),
      Retains P F (enlarged Q) (jointFiltration Q F) (old Q) ∧
      (∀ A, V.value A = W.value A ∘ old Q) ∧
      (∀ i, WhitePath V b γ (M i) (process (old Q) (A i)) (field (old Q) (w i))) ∧
      (∀ i, WhitePath V b γ (M i) (C i) (v i)) ∧
      (∀ᵐ z ∂enlarged Q, OrderedPaths M C z) ∧
      ((∀ᵐ ω ∂P, OrderedPaths M A ω) ∨
        ∃ i n, 0 < denseSeq ℝ≥0 n ∧
          0 < enlarged Q {z | A i (denseSeq ℝ≥0 n) (old Q z) ≠ C i (denseSeq ℝ≥0 n) z}) := by
  obtain ⟨Q,hQ,V,C,v,hr,he,ha',hv,ho⟩ := gaussian_coexists_scheme ha
  exact ⟨Q,hQ,V,C,v,hr,he,ha',hv,ho,ordered_or_different hr
    (fun i => (ha i).data) (fun i => (hv i).data) ho⟩

theorem stable_alternative {I : Type} [Countable I] [Nonempty I]
    {M : I → FiniteMeasure ℝ} {A : I → Paths.Process Ω} {w : I → Paths.Field Ω}
    (ha : ∀ i, LocalSolution D γ (M i) (A i) (w i)) :
    ∃ (Q : Measure (Ω × Bundle I)) (_ : IsProbabilityMeasure Q)
      (B : MarkedPRM δ (enlarged Q) (jointFiltration Q F))
      (C : I → Paths.Process (Enlarged Q)) (v : I → Paths.Field (Enlarged Q)),
      Retains P F (enlarged Q) (jointFiltration Q F) (old Q) ∧
      B.N = D.N ∘ old Q ∧ (∀ A, B.count A = D.count A ∘ old Q) ∧
      (∀ i, LocalSolution B γ (M i) (process (old Q) (A i)) (field (old Q) (w i))) ∧
      (∀ i, LocalSolution B γ (M i) (C i) (v i)) ∧
      (∀ᵐ z ∂enlarged Q, OrderedPaths M C z) ∧
      ((∀ᵐ ω ∂P, OrderedPaths M A ω) ∨
        ∃ i n, 0 < denseSeq ℝ≥0 n ∧
          0 < enlarged Q {z | A i (denseSeq ℝ≥0 n) (old Q z) ≠ C i (denseSeq ℝ≥0 n) z}) := by
  obtain ⟨Q,hQ,B,C,v,hr,he,hc,ha',hv,ho⟩ := stable_coexists ha
  exact ⟨Q,hQ,B,C,v,hr,he,hc,ha',hv,ho,ordered_or_different hr
    (fun i => (ha i).paths.weakData) (fun i => (hv i).paths.weakData) ho⟩

theorem gaussian_alternative {I : Type} [Countable I] [Nonempty I]
    {M : I → FiniteMeasure ℝ} {A : I → Paths.Process Ω} {w : I → Paths.Field Ω}
    (ha : ∀ i, Gaussian.Solution W γ (M i) (A i) (w i)) :
    ∃ (Q : Measure (Ω × Bundle I)) (_ : IsProbabilityMeasure Q)
      (V : WhiteNoise (enlarged Q) (jointFiltration Q F))
      (C : I → Paths.Process (Enlarged Q)) (v : I → Paths.Field (Enlarged Q)),
      Retains P F (enlarged Q) (jointFiltration Q F) (old Q) ∧
      (∀ A, V.value A = W.value A ∘ old Q) ∧
      (∀ i, Gaussian.Solution V γ (M i) (process (old Q) (A i)) (field (old Q) (w i))) ∧
      (∀ i, Gaussian.Solution V γ (M i) (C i) (v i)) ∧
      (∀ᵐ z ∂enlarged Q, OrderedPaths M C z) ∧
      ((∀ᵐ ω ∂P, OrderedPaths M A ω) ∨
        ∃ i n, 0 < denseSeq ℝ≥0 n ∧
          0 < enlarged Q {z | A i (denseSeq ℝ≥0 n) (old Q z) ≠ C i (denseSeq ℝ≥0 n) z}) := by
  obtain ⟨Q,hQ,V,C,v,hr,he,ha',hv,ho⟩ := gaussian_coexists ha
  exact ⟨Q,hQ,V,C,v,hr,he,ha',hv,ho,ordered_or_different hr
    (fun i => (ha i).paths.weakData) (fun i => (hv i).paths.weakData) ho⟩

end SHEClosed.Actual.Inclusion
