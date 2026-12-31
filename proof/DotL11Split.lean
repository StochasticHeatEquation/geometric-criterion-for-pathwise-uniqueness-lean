import DotL11ProfilePass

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


namespace Tilt

open Unified.Local16.Strong
open Unified.Laplace30 (ofFixed)

/-- Only deterministic approximation, independent of all drivers and laws. -/
def SmoothInput (T : ℝ≥0) : Prop :=
  ∀ K e R δ : ℝ, 0 < K → 0 < e → 0 < R → 0 < δ → δ ≤ 1 → SmoothFamily K e R δ T

/-- The branch hypotheses are α = 2 and α < 2 respectively.
Both use the identical approximation sequence, stopping rule and original driver. -/
def Branch (ok : RootAux.Admissible α γ) (r : Regularization α) (T : ℝ≥0)
    (flag : Prop) : Prop :=
  flag →
  ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
    (D : ClockRoot.Driver Q F α) (μ : Unified.Laplace30.State)
    (X : Paths.Process Ω) (a : Paths.Field Ω)
    (sol : SchemePath D r.scheme γ μ X a) (K e R δ : ℝ)
    (hk : 0 < K) (he : 0 < e) (_ : 0 < R) (hd : 0 < δ) (_ : δ ≤ 1),
    ∀ (f q : ℕ → Shape) (C : ℝ), RegularProfiles K e R δ T f q C →
      Approximation ok sol hk he hd R T f q

theorem test_of_parts (ok : RootAux.Admissible α γ)
    (hs : SmoothInput T) (hw : Branch.{u} ok r T (α = 2))
    (hj : Branch.{u} ok r T (α < 2)) : TestInput.{u} ok r T := by
  intro Ω m Q ip F iF jF D μ X a sol K e R δ hk he hR hd h1
  obtain ⟨f,q,C,hf⟩ := hs K e R δ hk he hR hd h1
  have h := (lt_or_eq_of_le ok.upper).elim hj hw
  exact actual_of_approximation ok sol hk he hd hf.toProfiles
    (h Ω Q F D μ X a sol K e R δ hk he hR hd h1 f q C hf)

theorem raw_of_parts (ok : RootAux.Admissible α γ)
    (hs : SmoothInput T) (hw : Branch.{u} ok r T (α = 2))
    (hj : Branch.{u} ok r T (α < 2)) : RawIto.{u} r γ T :=
  test_raw ok (test_of_parts ok hs hw hj)

def BranchFamily (ok : RootAux.Admissible α γ) (flag : Prop) : Prop :=
  ∀ T : ℝ≥0, 1 ≤ T → T ≤ 2 → ∀ᶠ b in regularLimit α,
    Branch.{u} ok (ofFixed b) T flag

theorem moving_of_parts (ok : RootAux.Admissible α γ)
    (hs : ∀ T : ℝ≥0, 1 ≤ T → T ≤ 2 → SmoothInput T)
    (hw : BranchFamily.{u} ok (α = 2))
    (hj : BranchFamily.{u} ok (α < 2)) : TestFamily.{u} ok := by
  intro T hT hT'
  filter_upwards [hw T hT hT',hj T hT hT'] with b hb hc
  exact test_of_parts ok (hs T hT hT') hb hc

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
