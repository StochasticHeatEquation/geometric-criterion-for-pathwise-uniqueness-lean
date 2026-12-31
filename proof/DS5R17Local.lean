import DS5R17Strict
import DS5R17Positive
import DS5R17Signed

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Couple Unified.Stable Unified.Local16 Unified.Local16.Strong
open Unified.Theory07.Killing (s s_pos s_anti)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance OneDriver)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Grid DS5.Detection
open G23.JointLaw (Space)
open RectangleScreen (Label t x)
open DS5.Gate09 (label cellEquiv labels_bijective Screen)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {q H a β K A D L B k b c C h R p₀ B₀ ρ γ α : ℝ} {hq : 2 < q} {hk : 0 < K}
    {j : Stable.Index} {U : Paths.Process Ω} {N : ℕ} {μ : State}
    {v₀ : Label h → Ω → ℝ}

open SHEUnified.Group19.Killed (Right FixedPull)
open DotCM.Canon (driver law Sample history)
open DS5.WhitePush (price)
open DS5.V10 SHEUnified.Group12 SHEUnified.DC30
open Unified.Local17
variable {J : ℕ} {W : WhiteNoise P F}

open Unified.Local17.Physical (orderedAlpha orderedKernel powerIndex)
open SHEUnified.L14Increment (strict_fixed rigidData)

def LocalTasks (γ ρ : ℝ) (i : Option Stable.Index) : Prop :=
  match i with
  | none => WhiteLocal γ
  | some j => ∀ μ : State, μ ≠ 0 → MarkSites j γ ρ μ

theorem local_sites {i : Option Stable.Index} (job : LocalTasks γ ρ i) : Sites γ ρ i := by
  cases i with
  | none => exact evolve_of_local job
  | some j => exact fun μ hμ => tables_of_sites (job μ hμ)

theorem at_local {i : Option Stable.Index} {M : Physical.Law}
    {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (paper : PaperWitness.{w} (orderedAlpha i) γ M ρ G G')
    (hr : powerIndex (orderedAlpha i) γ + ρ < 1)
    (endpoint : Unified.Gain37.Endpoint.{0} (orderedAlpha i) γ)
    (job : LocalTasks γ ρ i) : Goal γ i :=
  at_witness hg paper hr endpoint (local_sites job)

end DS5.RealRows
