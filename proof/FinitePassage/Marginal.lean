import Actual.ObservedFactor
import Actual.TerminalLaw
import DotPhysicalPRM

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 600000
noncomputable section
namespace SHEClosed.Actual.Passage
open SheTheorem Stable Limit Driven PathSpace Slice

open Tight PathSpace.Group08
attribute [local instance] measure_borel measure_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ}
    [IsProbabilityMeasure Q] {G : Filtration ℝ≥0 l}
    {a γ : ℝ} {δ : Index} {k : ℕ} {t : ℝ≥0}

theorem readings_generate :
    (inferInstance : MeasurableSpace (FiniteMeasure ℝ)) ≤
      MeasurableSpace.comap readings inferInstance := by
  apply le_trans (le_of_eq measure_borel.measurable_eq)
  apply MeasurableSpace.generateFrom_le
  intro U hU
  obtain ⟨V,hV,rfl⟩ := readings_inducing.isOpen_iff.mp hU
  exact ⟨V,hV.measurableSet,rfl⟩

/-- Equality of the complete measure-valued laws. The null set in sample_eq
can depend on t, as required for a fixed terminal time. -/
theorem observation_law [F.IsComplete P] [G.IsComplete Q]
    (D : MarkedPRM δ P F) (B : MarkedPRM δ Q G) (L : Layer δ k)
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (h : Admissible a γ) (ht : 0 < t) :
    P.map (observation D L μ b hk h.range t) =
      Q.map (observation B L μ b hk h.range t) := by
  refine Law.through (observation_meas D L μ b hk h.range h ht)
    (observation_meas B L μ b hk h.range h ht) readings_meas readings_generate ?_
  have hf := Law.sample_meas L μ b hk h.range t
  have hd := Measure.measurable_measure.mpr D.eval
  have hb := Measure.measurable_measure.mpr B.eval
  rw [Measure.map_congr (Law.sample_eq D L μ b hk h.range ht),
      Measure.map_congr (Law.sample_eq B L μ b hk h.range ht),
      ← Measure.map_map hf hd,← Measure.map_map hf hb,Law.point_law D B]

/-- Projection of an actual random measure across a probability extension.
Outer set probabilities suffice, so the base need not be complete or standard Borel. -/
theorem project_marginal {π : Λ → Ω}
    (prob : ∀ E : Set Ω, Q (π ⁻¹' E) = P E) {f : Ω → FiniteMeasure ℝ}
    {g : Λ → FiniteMeasure ℝ} (hg : Measurable g) (he : f ∘ π =ᵐ[Q] g) :
    AEMeasurable f P ∧ P.map f = Q.map g := by
  have h : AEMeasurable (f ∘ π) Q := hg.aemeasurable.congr he.symm
  have hf : AEMeasurable f P := by
    apply NullMeasurable.aemeasurable
    intro B hB
    let E := f ⁻¹' B
    have hm : NullMeasurableSet (π ⁻¹' E) Q := h.nullMeasurable hB
    have hh : (π ⁻¹' E) =ᵐ[Q] (π ⁻¹' toMeasurable P E) :=
      ae_eq_of_subset_of_measure_ge (preimage_mono (subset_toMeasurable P E))
        (by rw [prob,prob,measure_toMeasurable]) hm (measure_ne_top _ _)
    refine ⟨toMeasurable P E,measurableSet_toMeasurable _ _,?_⟩
    exact (projection_ae prob (A:=fun ω => ω ∈ E ↔ ω ∈ toMeasurable P E)).mp hh
  refine ⟨hf,?_⟩
  rw [← Measure.map_congr he]
  ext s hs
  rw [Measure.map_apply_of_aemeasurable hf hs,Measure.map_apply_of_aemeasurable h hs]
  exact (prob (f ⁻¹' s)).symm

def TerminalLaws {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    (Pn : ∀ n, Measure (Ωn n)) (X : ∀ n, Paths.Process (Ωn n)) (t : ℝ≥0)
    (S : Marginal → Prop) : Prop :=
  ∃ p : ℕ → Marginal, (∀ n, AEMeasurable (X n t) (Pn n) ∧
    (Pn n).map (X n t) = (p n).toMeasure) ∧ TerminalClause S p

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.readings_generate
#print axioms SHEClosed.Actual.Passage.readings_generate
#check @SHEClosed.Actual.Passage.observation_law
#print axioms SHEClosed.Actual.Passage.observation_law
#check @SHEClosed.Actual.Passage.project_marginal
#print axioms SHEClosed.Actual.Passage.project_marginal
#check @SHEClosed.Actual.Passage.TerminalLaws
#print axioms SHEClosed.Actual.Passage.TerminalLaws
