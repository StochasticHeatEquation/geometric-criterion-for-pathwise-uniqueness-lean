import Unified.L15Boundary.BoundaryClaims
import Group12Main.FromLocal

/-! A single local survival estimate suffices. No exponent, function,
dyadic limit, support witness, or dimension estimate is an input. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section

namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    {K : Law} {Φ : FM → ℝ} {α γ k T ρ A D θ M b : ℝ}

open Unified.Theory14

/-- One actual probability transition at a single, fixed scale. -/
def OneStep (α γ : ℝ) : Prop :=
  ∃ K : Law, Local17.Physical.actualLaw.{0} K α γ ∧
    Local17.Physical.localSurvival K (scaling α γ) (1/1024)

/-- The existential witnesses are retained for reuse in other arguments. -/
def WitnessedBoundary (α γ : ℝ) : Prop :=
  ∃ (K : Law) (ρ : ℝ) (Φ : FM → ℝ) (G : Measure ℝ → ℝ),
    Group12.PaperWitness.{v} α γ K ρ Φ G ∧ BoundaryConclusions.{v} K α γ ρ Φ

/-- Equality here is only between kernels in the same universe. -/
theorem unique_kernel {J : Law} (a : Local17.Physical.actualLaw.{0} K α γ)
    (b : Local17.Physical.actualLaw.{0} J α γ) : K = J := by
  rcases a with ⟨ha,rfl,rfl,_⟩ | ⟨i,ha,rfl,rfl,_⟩
  · rcases b with ⟨hb,_,rfl,_⟩ | ⟨j,hb,e,rfl,_⟩
    · rfl
    · exact (j.property.2.ne e.symm).elim
  · rcases b with ⟨hb,e,rfl,_⟩ | ⟨j,hb,e,rfl,_⟩
    · exact (i.property.2.ne e).elim
    · have hij : i = j := Subtype.ext e
      subst j
      rfl

theorem boundaries_of_one_step (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (step : OneStep α γ) : WitnessedBoundary.{v} α γ := by
  obtain ⟨J,law,localStep⟩ := step
  have every : ∀ K, Local17.Physical.actualLaw.{0} K α γ →
      Local17.Physical.localSurvival K (Local17.Physical.powerIndex α γ) (1/1024) := by
    intro K hk
    rw [unique_kernel hk law]
    exact localStep
  obtain ⟨K,ρ,Φ,G,w⟩ := Group12.spectral_from_local_survival.{v} ha hg every
  exact ⟨K,ρ,Φ,G,w,boundaries_of_paper ha hg w⟩

/-- The exact pair of exponent predicates in the scaling definition. -/
theorem dimension_of_one_step (ha : 1 < α) (hu : α ≤ 2)
    (hg : 1/α ≤ γ) (hl : γ < 1) (step : OneStep α γ) :
    ∃ ρ : ℝ, ρ ∈ Ioo (0:ℝ) (1/2) ∧ SomeReturn.{v} α γ ρ ∧
      BoundaryExponent.{v} α γ ρ := by
  obtain ⟨_,ρ,_,_,_,h⟩ := boundaries_of_one_step.{v} ⟨ha,hu⟩ ⟨hg,hl⟩ step
  exact ⟨ρ,h.exponent,h.returns,h.dimension⟩

end SHEUnified.BoundaryFive
