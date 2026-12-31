import Unified.Local16.StrongSeriesActual
import Unified.Local16.StrongCoreExtension
import Unified.Local16.StrongLaw
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/- One simultaneous experiment for any of the required starts. The
standard Borel core is a conclusion. No measurable choice of the
experiment as a function of the family is made. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Local16.Strong
open Couple (Core core_completion)
open SHEClosed.Actual.Tight
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath OrderedPaths
  Enlarged enlarged jointFiltration)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
variable {I : Type} [Countable I] (M : I → FiniteMeasure ℝ) {γ : ℝ}

theorem white_common [Nonempty I] (b : Fixed 2) (h : RootAux.Admissible 2 γ) :
    ∃ (S : G23.JointLaw.Space.{0}) (_ : Core S.P) (W : WhiteNoise S.P S.ℱ)
      (X : I → Paths.Process S.Ω) (u : I → Paths.Field S.Ω),
      (∀ i, WhitePath W b.scheme γ (M i) (X i) (u i)) ∧
      ∀ᵐ z ∂S.P, OrderedPaths M X z := by
  obtain ⟨ν,W,X,u,hx,ho⟩ := white_series_sample M b.scheme h.power h.sub
  exact ⟨⟨Series.Sample ν,Series.prob ν,Series.filtration ν⟩,core_completion (ν : Measure (Series.Bundle I)),W,X,u,hx,ho⟩

theorem marked_common (δ : Stable.Index) (b : Fixed δ.val) (h : RootAux.Admissible δ.val γ) :
    ∃ (S : G23.JointLaw.Space.{0}) (_ : Core S.P) (D : Stable.MarkedPRM δ S.P S.ℱ)
      (X : I → Paths.Process S.Ω) (u : I → Paths.Field S.Ω),
      (∀ i, MarkedPath D b.scheme γ (M i) (X i) (u i)) ∧
      ∀ᵐ z ∂S.P, OrderedPaths M X z := by
  obtain ⟨Q,hQ,D,X,u,hq,hx,ho⟩ := marked_series_sample M δ b.scheme h.power h.sub
  letI : StandardBorelSpace Cloud := by
    change StandardBorelSpace (ℕ → ℕ × (ℕ → ℝ≥0 × ℝ × ℝ))
    letI : ∀ n : ℕ, StandardBorelSpace (ℝ≥0 × ℝ × ℝ) := fun _ => by infer_instance
    letI : StandardBorelSpace (ℕ → ℝ≥0 × ℝ × ℝ) := StandardBorelSpace.pi_countable
    letI : StandardBorelSpace (ℕ × (ℕ → ℝ≥0 × ℝ × ℝ)) := StandardBorelSpace.prod
    letI : ∀ n : ℕ, StandardBorelSpace (ℕ × (ℕ → ℝ≥0 × ℝ × ℝ)) := fun _ => inferInstance
    exact StandardBorelSpace.pi_countable
  exact ⟨⟨Enlarged Q,enlarged Q,jointFiltration Q (sourceFiltration δ)⟩,core_extension (cloudLaw δ) Q hq,D,X,u,hx,ho⟩

end Unified.Local16.Strong

#check @Unified.Local16.Strong.white_common
#print axioms Unified.Local16.Strong.white_common
#check @Unified.Local16.Strong.marked_common
#print axioms Unified.Local16.Strong.marked_common
