import DotL11Driver
import DotL11Energy
import DotL11ActualSums
import DotStopJoin

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


open Tilt
open Unified.Local16.Strong
open Unified.Laplace30 (ofFixed)

/-- Full original quantifiers, with either the scalar log read or the two
finite-mesh error estimates available on the same path, filtration and law. -/
def Identification (r : Regularization α) (γ : ℝ) (T : ℝ≥0) : Prop :=
  ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
    (D : ClockRoot.Driver Q F α) (μ : Unified.Laplace30.State)
    (X : Paths.Process Ω) (a : Paths.Field Ω),
    SchemePath D r.scheme γ μ X a → ∀ K e R δ : ℝ,
    0 < K → 0 < e → 0 < R → 0 < δ → δ ≤ 1 →
    (∀ n : ℕ, ∃ L, DriverLog D L ∧ LogRead Q r γ K e R δ T μ X a n L) ∨
    (∀ n : ℕ, IsStoppingTime F (fun ω => (cut a T n ω : WithTop ℝ≥0)) →
      ∀ s t : ℝ≥0, s ≤ t → t ≤ T → StepWitness Q F r γ K e R δ T X a n s t)

theorem identified_raw (ok : RootAux.Admissible α γ) (h : Identification.{u} r γ T) :
    RawIto.{u} r γ T := by
  intro Ω m Q ip F iF jF D μ X a hs K e R δ hK he hR hd h1
  rcases h Ω Q F D μ X a hs K e R δ hK he hR hd h1 with hl|hp
  · exact raw_log ok hs hK he hd hl
  · exact raw_steps ok hs hK he hd hp

def Family (α γ : ℝ) : Prop :=
  ∀ T : ℝ≥0, 1 ≤ T → T ≤ 2 → ∀ᶠ b in regularLimit α,
    Identification.{u} (ofFixed b) γ T

theorem identified_input (ok : RootAux.Admissible α γ) (h : Family.{u} α γ) :
    Input.{u} α γ :=
  fun T hT hT' => (h T hT hT').mono fun _ hb => Or.inr (Or.inl (identified_raw ok hb))

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop

namespace Unified.VisitPair.L11
open DotIntegrals.Localized (horizon)
open DotIntegrals.Localized.Link30 (Comparison)
open DotIntegrals.Localized.Link30.FixedGrid (PairInput UpperInput)
open DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
variable {α γ H : ℝ}

theorem identified_local_input (ok : RootAux.Admissible α γ) (hH : horizon 1 γ ≤ H)
    (br : UpperInput.{u} α γ ∨ Descent.{u} α γ)
    (h : Family.{u} α γ)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : PairInput.{u} α γ) :
    ∀ C : ℝ, 0 < C → ∃ R ε B, 8 ≤ R ∧ 0 < ε ∧ 0 < B ∧ LocalInput.{u} α γ H C R ε B :=
  stopped_local_input ok hH br (identified_input ok h) pass cor

end Unified.VisitPair.L11
end
