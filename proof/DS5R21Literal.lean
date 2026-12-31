import DS5R21Detection
import DS5R20Literal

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
namespace DS5.RealRows.Front
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
open Unified.Local17.Physical (orderedAlpha orderedKernel powerIndex)
namespace Actual
universe v u
variable {γ τ : ℝ}

/-- The same exponent gives the return estimate, the boundary exponent,
    both signs of the physical trials, and the terminal observable. -/
theorem detection_bundle (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : SHEUnified.BoundaryFive.SomeReturn.{v} (orderedAlpha i) γ τ)
    (hr : powerIndex (orderedAlpha i) γ + τ < 1) :
    ∃ H G, SHEUnified.Group12.PaperWitness.{0} (orderedAlpha i) γ
        (orderedKernel.{0} i hg) τ H G ∧
      ManyLog.Return.{0} (orderedAlpha i) γ τ ∧
      SHEUnified.BoundaryFive.BoundaryExponent.{u} (orderedAlpha i) γ τ ∧
      Supply γ τ i ∧ Goal γ i :=
  match literal_bundle.{v,u} i hg ret with
  | ⟨H,G,p,r,b,s,_⟩ => ⟨H,G,p,r,b,s,detection i hg r hr⟩

theorem detection_original (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : SHEUnified.BoundaryFive.SomeReturn.{v} (orderedAlpha i) γ τ)
    (hr : powerIndex (orderedAlpha i) γ + τ < 1) : Goal γ i :=
  detect_literal_dual i hg ret hr (fun _ => L18Link19.Delivery.original_dual)

theorem white_original (hg : 1/2 ≤ γ ∧ γ < 1)
    (ret : SHEUnified.BoundaryFive.SomeReturn.{v} 2 γ τ)
    (hr : powerIndex 2 γ + τ < 1) :
      ∀ μ : State, μ ≠ 0 →
        ∃ (S : Space.{0}) (W : WhiteNoise S.P S.ℱ)
          (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
            Gaussian.Solution W γ μ Y x ∧
              0 < ∫ z, condVar (whiteInput W)
                (fun ω => Real.arctan ((Y 2 ω).mass : ℝ)) S.P z ∂S.P :=
  detection_original none hg ret hr

theorem marked_original (j : Stable.Index) (hg : 1/j.val ≤ γ ∧ γ < 1)
    (ret : SHEUnified.BoundaryFive.SomeReturn.{v} j.val γ τ)
    (hr : powerIndex j.val γ + τ < 1) :
      ∀ μ : State, μ ≠ 0 →
        ∃ (S : Space.{0}) (W : MarkedPRM j S.P S.ℱ)
          (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
            LocalSolution W γ μ Y x ∧
              0 < ∫ z, condVar (augment S.P (allCounts W))
                (fun ω => Real.arctan ((Y 2 ω).mass : ℝ)) S.P z ∂S.P :=
  detection_original (some j) hg ret hr

#check @detection_bundle
#print axioms detection_bundle
#check @detection_original
#print axioms detection_original
#check @white_original
#print axioms white_original
#check @marked_original
#print axioms marked_original
#print DS5.RealRows.Goal
end Actual
end DS5.RealRows.Front
