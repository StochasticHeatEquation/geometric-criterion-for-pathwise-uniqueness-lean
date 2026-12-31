import G19EventSplit
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open TopologicalSpace
open scoped ProbabilityTheory
variable {Ω Λ E T : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Λ]
  [MeasurableSpace E] [MeasurableSpace T]
  {P : Measure Ω} {Q : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {Y : Ω → E} {V : ℕ → Ω → T} {Z : Λ → T} {p : Λ → Ω}

variable [TopologicalSpace E] [BorelSpace E] [MetrizableSpace E] [SecondCountableTopology E]
  [TopologicalSpace T] [BorelSpace T] [MetrizableSpace T] [SecondCountableTopology T]

theorem EventConvergence.continuous (h : EventConvergence P V Q p Z)
    {g : T → E} (hg : Continuous g) :
    EventConvergence P (fun n => g ∘ V n) Q p (g ∘ Z) :=
  fun A ha c => h A ha (c.compContinuous ⟨g,hg⟩)

theorem EventConvergence.pull (h : EventConvergence P V Q p Z)
    (hp : Measurable p) (hz : Measurable Z)
    {Δ : Type*} [MeasurableSpace Δ] {R : Measure Δ} {i : Δ → Λ}
    (hi : MeasurePreserving i R Q) :
    EventConvergence P V R (p ∘ i) (Z ∘ i) := by
  intro A hA g
  have e := h A hA g
  have id' := (hi.restrict_preimage (hp hA)).map_eq
  rw [← id',integral_map hi.measurable.aemeasurable
    (show Measurable (fun w => g (Z w)) from
      g.continuous.measurable.comp hz).aestronglyMeasurable] at e
  exact e

theorem changed_target {R : Measure E} [IsProbabilityMeasure R] {X : ℕ → Ω → E} {z : Λ → E}
    (h : TendstoInDistribution X atTop id (fun _ => P) R)
    (hz : MeasurePreserving z Q R) :
    TendstoInDistribution X atTop z (fun _ => P) Q := by
  refine ⟨h.forall_aemeasurable,hz.measurable.aemeasurable,?_⟩
  rw [show (Q.map z).toProbabilityMeasure = (R.map id).toProbabilityMeasure from
    ProbabilityMeasure.toMeasure_injective (hz.map_eq.trans Measure.map_id.symm)]
  exact h.tendsto

universe a b
theorem extend_law {Ω : Type a} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → E}
    {D : Type b} [MeasurableSpace D] [TopologicalSpace D] [BorelSpace D]
    [MetrizableSpace D] [SecondCountableTopology D] [Nonempty D] [StandardBorelSpace D]
    {X : ℕ → Ω → D} [IsCompletelyPseudoMetrizableSpace E]
    (hy : Measurable Y) (hx : ∀ n, Measurable (X n))
    (coding : ∀ n, ∃ c : E → D, Measurable c ∧ X n = c ∘ Y)
    (ht : TightRV (fun _ => P) X) :
    ∃ (Λ : Type (max a b)) (_ : MeasurableSpace Λ) (Q : Measure Λ)
      (_ : IsProbabilityMeasure Q) (_ : Q.IsComplete) (p : Λ → Ω) (Z : Λ → D) (k : ℕ → ℕ),
      MeasurePreserving p Q P ∧ Measurable Z ∧ StrictMono k ∧
      EventConvergence P (X ∘ k) Q p Z ∧
      TendstoInDistribution (fun n => joinSample Y (X (k n))) atTop (joinSample (Y ∘ p) Z)
        (fun _ => P) Q := by
  obtain ⟨k,K,inst,hk,h⟩ := extract_joint hy hx ht
  let R := P ⊗ₘ K.comap Y hy
  have hp : MeasurePreserving Prod.fst R P := ⟨measurable_fst,Measure.fst_compProd _ _⟩
  have hu := completed_preserving R
  haveI : IsProbabilityMeasure R.completion := ⟨measure_univ (μ:=R)⟩
  have ev := event_limit (V:=X ∘ k) hy (fun n => hx _) (fun _ => coding _) h
  refine ⟨NullMeasurableSpace _ R,_,R.completion,inferInstance,inferInstance,
    Prod.fst ∘ id,Prod.snd ∘ id,k,hp.comp hu,measurable_snd.comp hu.measurable,hk,
    ev.pull measurable_fst measurable_snd hu,?_⟩
  exact changed_target (X:=fun n => joinSample Y (X (k n))) h
    ((lifted_joint hy K).comp hu)

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.EventConvergence.continuous
#print axioms SHEUnified.Group19.Triangle.EventConvergence.continuous
#check @SHEUnified.Group19.Triangle.EventConvergence.pull
#print axioms SHEUnified.Group19.Triangle.EventConvergence.pull
#check @SHEUnified.Group19.Triangle.changed_target
#print axioms SHEUnified.Group19.Triangle.changed_target
#check @SHEUnified.Group19.Triangle.extend_law
#print axioms SHEUnified.Group19.Triangle.extend_law

