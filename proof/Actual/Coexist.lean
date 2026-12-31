import Actual.ReflectOrder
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

/- On one enlargement of the given experiment, all supplied paths still
solve their own equations. A second family on that very driver is ordered.
This gives no a priori identification of the two families. -/
theorem stable_coexists_scheme {I : Type} [Countable I] [Nonempty I]
    {M : I → FiniteMeasure ℝ} {A : I → Paths.Process Ω} {w : I → Paths.Field Ω} {b : Scheme δ.val}
    (ha : ∀ i, MarkedPath D b γ (M i) (A i) (w i)) :
    ∃ (Q : Measure (Ω × Bundle I)) (_ : IsProbabilityMeasure Q)
      (B : MarkedPRM δ (enlarged Q) (jointFiltration Q F))
      (C : I → Paths.Process (Enlarged Q)) (v : I → Paths.Field (Enlarged Q)),
      Retains P F (enlarged Q) (jointFiltration Q F) (old Q) ∧
      B.N = D.N ∘ old Q ∧ (∀ A, B.count A = D.count A ∘ old Q) ∧
      (∀ i, MarkedPath B b γ (M i) (process (old Q) (A i)) (field (old Q) (w i))) ∧
      (∀ i, MarkedPath B b γ (M i) (C i) (v i)) ∧
      ∀ᵐ z ∂enlarged Q, OrderedPaths M C z := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨hg,hg'⟩ := (ha i).range
  have hj : StrictMono (fun k : ℕ => k+2) := fun _ _ h => Nat.add_lt_add_right h 2
  obtain ⟨_,Q,hQ,B,C,_,hq,hf,he,hc,_,hx,ho⟩ :=
    stable_family M (j:=fun n => n+2) (fun _ => Nat.succ_pos _) hj.tendsto_atTop D b hg hg'
  have hr : Retains P F (enlarged Q) (jointFiltration Q F) (old Q) := ⟨hq,hf⟩
  exact ⟨Q,hQ,B,C,fun j => display (fields Q j),hr,he,hc,
    fun j => hr.markedPath he (ha j),fun j => (hx j).2,ho⟩

theorem gaussian_coexists_scheme {I : Type} [Countable I] [Nonempty I]
    {M : I → FiniteMeasure ℝ} {A : I → Paths.Process Ω} {w : I → Paths.Field Ω} {b : Scheme 2}
    (ha : ∀ i, WhitePath W b γ (M i) (A i) (w i)) :
    ∃ (Q : Measure (Ω × Bundle I)) (_ : IsProbabilityMeasure Q)
      (V : WhiteNoise (enlarged Q) (jointFiltration Q F))
      (C : I → Paths.Process (Enlarged Q)) (v : I → Paths.Field (Enlarged Q)),
      Retains P F (enlarged Q) (jointFiltration Q F) (old Q) ∧
      (∀ A, V.value A = W.value A ∘ old Q) ∧
      (∀ i, WhitePath V b γ (M i) (process (old Q) (A i)) (field (old Q) (w i))) ∧
      (∀ i, WhitePath V b γ (M i) (C i) (v i)) ∧
      ∀ᵐ z ∂enlarged Q, OrderedPaths M C z := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨hg,hg'⟩ := (ha i).range
  have hj : StrictMono (fun k : ℕ => k+2) := fun _ _ h => Nat.add_lt_add_right h 2
  obtain ⟨_,Q,hQ,V,C,_,hq,hf,he,_,hx,ho⟩ :=
    gaussian_family M (j:=fun n => n+2) (fun _ => Nat.succ_pos _) hj.tendsto_atTop W b hg hg'
  have hr : Retains P F (enlarged Q) (jointFiltration Q F) (old Q) := ⟨hq,hf⟩
  exact ⟨Q,hQ,V,C,fun j => display (fields Q j),hr,he,
    fun j => hr.whitePath he (ha j),fun j => (hx j).2,ho⟩

theorem stable_coexists {I : Type} [Countable I] [Nonempty I]
    {M : I → FiniteMeasure ℝ} {A : I → Paths.Process Ω} {w : I → Paths.Field Ω}
    (ha : ∀ i, LocalSolution D γ (M i) (A i) (w i)) :
    ∃ (Q : Measure (Ω × Bundle I)) (_ : IsProbabilityMeasure Q)
      (B : MarkedPRM δ (enlarged Q) (jointFiltration Q F))
      (C : I → Paths.Process (Enlarged Q)) (v : I → Paths.Field (Enlarged Q)),
      Retains P F (enlarged Q) (jointFiltration Q F) (old Q) ∧
      B.N = D.N ∘ old Q ∧ (∀ A, B.count A = D.count A ∘ old Q) ∧
      (∀ i, LocalSolution B γ (M i) (process (old Q) (A i)) (field (old Q) (w i))) ∧
      (∀ i, LocalSolution B γ (M i) (C i) (v i)) ∧
      ∀ᵐ z ∂enlarged Q, OrderedPaths M C z := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨hg,hg'⟩ := (ha i).admissible
  have hj : StrictMono (fun k : ℕ => k+2) := fun _ _ h => Nat.add_lt_add_right h 2
  obtain ⟨_,Q,hQ,B,C,_,hq,hf,he,hc,_,hx,ho⟩ :=
    stable_family M (j:=fun n => n+2) (fun _ => Nat.succ_pos _) hj.tendsto_atTop D .power hg hg'
  have hr : Retains P F (enlarged Q) (jointFiltration Q F) (old Q) := ⟨hq,hf⟩
  exact ⟨Q,hQ,B,C,fun j => display (fields Q j),hr,he,hc,
    fun j => hr.stable he (ha j),fun j => marked_original (hx j).2 (ha j).nonzero,ho⟩

theorem gaussian_coexists {I : Type} [Countable I] [Nonempty I]
    {M : I → FiniteMeasure ℝ} {A : I → Paths.Process Ω} {w : I → Paths.Field Ω}
    (ha : ∀ i, Gaussian.Solution W γ (M i) (A i) (w i)) :
    ∃ (Q : Measure (Ω × Bundle I)) (_ : IsProbabilityMeasure Q)
      (V : WhiteNoise (enlarged Q) (jointFiltration Q F))
      (C : I → Paths.Process (Enlarged Q)) (v : I → Paths.Field (Enlarged Q)),
      Retains P F (enlarged Q) (jointFiltration Q F) (old Q) ∧
      (∀ A, V.value A = W.value A ∘ old Q) ∧
      (∀ i, Gaussian.Solution V γ (M i) (process (old Q) (A i)) (field (old Q) (w i))) ∧
      (∀ i, Gaussian.Solution V γ (M i) (C i) (v i)) ∧
      ∀ᵐ z ∂enlarged Q, OrderedPaths M C z := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨hg,hg'⟩ := (ha i).admissible
  have hj : StrictMono (fun k : ℕ => k+2) := fun _ _ h => Nat.add_lt_add_right h 2
  obtain ⟨_,Q,hQ,V,C,_,hq,hf,he,_,hx,ho⟩ :=
    gaussian_family M (j:=fun n => n+2) (fun _ => Nat.succ_pos _) hj.tendsto_atTop W .power hg hg'
  have hr : Retains P F (enlarged Q) (jointFiltration Q F) (old Q) := ⟨hq,hf⟩
  exact ⟨Q,hQ,V,C,fun j => display (fields Q j),hr,he,
    fun j => hr.gaussian he (ha j),fun j => white_original (hx j).2 (ha j).nonzero,ho⟩

end SHEClosed.Actual.Inclusion
