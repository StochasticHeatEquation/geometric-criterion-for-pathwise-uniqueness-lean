import DotL11CanonicalReading

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt
open Unified.Gaussian
variable {φ ψ : Mild.Family} {C : ℝ} {t : ℝ≥0} {s : ℝ}
    {f q : ℕ → Shape} {G : Mild.Test → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}

open Unified.Local16.Strong
open Unified.Laplace30 (ofFixed)

def SingleBranch (ok : RootAux.Admissible α γ) (r : Regularization α) (T : ℝ≥0)
    (flag : Prop) : Prop :=
  flag →
  ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
    (D : ClockRoot.Driver Q F α) (μ : Unified.Laplace30.State)
    (X : Paths.Process Ω) (a : Paths.Field Ω)
    (sol : SchemePath D r.scheme γ μ X a) (K e R δ : ℝ)
    (hk : 0 < K) (he : 0 < e) (_ : 0 < R) (hd : 0 < δ) (_ : δ ≤ 1),
    SingleRead ok sol hk he hd R T

theorem branch_of_single (ok : RootAux.Admissible α γ) {flag : Prop}
    (h : SingleBranch.{u} ok r T flag) : Branch.{u} ok r T flag := by
  intro hα Ω m Q ip F iF jF D μ X a sol K e R δ hk he hR hd h1 f q C hf
  exact approximation_of_single ok sol hk he hd hf
    (h hα Ω Q F D μ X a sol K e R δ hk he hR hd h1)

theorem common_raw (ok : RootAux.Admissible α γ) (hs : SmoothInput T)
    (hw : SingleBranch.{u} ok r T (α = 2)) (hj : SingleBranch.{u} ok r T (α < 2)) :
    RawIto.{u} r γ T :=
  raw_of_parts ok hs (branch_of_single ok hw) (branch_of_single ok hj)

def SingleFamily (ok : RootAux.Admissible α γ) (flag : Prop) : Prop :=
  ∀ T : ℝ≥0, 1 ≤ T → T ≤ 2 → ∀ᶠ b in regularLimit α,
    SingleBranch.{u} ok (ofFixed b) T flag

theorem branch_family_of_single (ok : RootAux.Admissible α γ) {flag : Prop}
    (h : SingleFamily.{u} ok flag) : BranchFamily.{u} ok flag :=
  fun T hT hT' => (h T hT hT').mono fun _ hb => branch_of_single ok hb

theorem common_test_family (ok : RootAux.Admissible α γ)
    (hs : ∀ T : ℝ≥0, 1 ≤ T → T ≤ 2 → SmoothInput T)
    (hw : SingleFamily.{u} ok (α = 2))
    (hj : SingleFamily.{u} ok (α < 2)) : TestFamily.{u} ok :=
  moving_of_parts ok hs (branch_family_of_single ok hw) (branch_family_of_single ok hj)

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop

namespace Unified.VisitPair.L11
open DotIntegrals.Localized (horizon)
open DotIntegrals.Localized.Link30 (Comparison)
open DotIntegrals.Localized.Link30.FixedGrid (PairInput UpperInput)
open DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
variable {α γ H : ℝ}

theorem common_local_input (ok : RootAux.Admissible α γ) (hH : horizon 1 γ ≤ H)
    (br : UpperInput.{u} α γ ∨ Descent.{u} α γ)
    (hs : ∀ T : ℝ≥0, 1 ≤ T → T ≤ 2 → Tilt.SmoothInput T)
    (hw : Tilt.SingleFamily.{u} ok (α = 2))
    (hj : Tilt.SingleFamily.{u} ok (α < 2))
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : PairInput.{u} α γ) :
    ∀ C : ℝ, 0 < C → ∃ R ε B, 8 ≤ R ∧ 0 < ε ∧ 0 < B ∧ LocalInput.{u} α γ H C R ε B :=
  moving_local_input ok hH br (Tilt.common_test_family ok hs hw hj) pass cor

end Unified.VisitPair.L11
end
