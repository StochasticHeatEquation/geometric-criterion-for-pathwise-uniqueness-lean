import DS5R20Rows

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
open Unified.Gain37 (Quantitative physical_unit_gain full_small Endpoint)


variable {i : Option Stable.Index} {M : Physical.Law}
    {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ} {τ : ℝ}


namespace Actual


theorem white (hg : 1/2 ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} 2 γ τ)
    (hr : powerIndex 2 γ + τ < 1)
    (high : Real.sqrt (3/2)-1/2 < powerIndex 2 γ →
      L29Shape.ShapeStatement 2 (2*γ)) :
      ∀ μ : State, μ ≠ 0 →
        ∃ (S : Space.{0}) (W : WhiteNoise S.P S.ℱ)
          (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
            Gaussian.Solution W γ μ Y x ∧
              0 < ∫ z, condVar (whiteInput W)
                (fun ω => Real.arctan ((Y 2 ω).mass : ℝ)) S.P z ∂S.P :=
  detect none hg ret hr high

theorem white_low (hg : 1/2 ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} 2 γ τ)
    (hr : powerIndex 2 γ + τ < 1)
    (small : powerIndex 2 γ ≤ Real.sqrt (3/2)-1/2) :
      ∀ μ : State, μ ≠ 0 →
        ∃ (S : Space.{0}) (W : WhiteNoise S.P S.ℱ)
          (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
            Gaussian.Solution W γ μ Y x ∧
              0 < ∫ z, condVar (whiteInput W)
                (fun ω => Real.arctan ((Y 2 ω).mass : ℝ)) S.P z ∂S.P :=
  detect_low none hg ret hr small

theorem marked (j : Stable.Index) (hg : 1/j.val ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hr : powerIndex j.val γ + τ < 1)
    (high : Real.sqrt (3/2)-1/2 < powerIndex j.val γ →
      L29Shape.ShapeStatement j.val (j.val*γ)) :
      ∀ μ : State, μ ≠ 0 →
        ∃ (S : Space.{0}) (W : MarkedPRM j S.P S.ℱ)
          (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
            LocalSolution W γ μ Y x ∧
              0 < ∫ z, condVar (augment S.P (allCounts W))
                (fun ω => Real.arctan ((Y 2 ω).mass : ℝ)) S.P z ∂S.P :=
  detect (some j) hg ret hr high

theorem marked_low (j : Stable.Index) (hg : 1/j.val ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hr : powerIndex j.val γ + τ < 1)
    (small : powerIndex j.val γ ≤ Real.sqrt (3/2)-1/2) :
      ∀ μ : State, μ ≠ 0 →
        ∃ (S : Space.{0}) (W : MarkedPRM j S.P S.ℱ)
          (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
            LocalSolution W γ μ Y x ∧
              0 < ∫ z, condVar (augment S.P (allCounts W))
                (fun ω => Real.arctan ((Y 2 ω).mass : ℝ)) S.P z ∂S.P :=
  detect_low (some j) hg ret hr small

/-- A genuine endpoint. The very same physical witness gives the strict
    window at α = 2 and γ = 1/2, without a separate return hypothesis. -/
theorem white_endpoint :
      ∀ μ : State, μ ≠ 0 →
        ∃ (S : Space.{0}) (W : WhiteNoise S.P S.ℱ)
          (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
            Gaussian.Solution W (1/2) μ Y x ∧
              0 < ∫ z, condVar (whiteInput W)
                (fun ω => Real.arctan ((Y 2 ω).mass : ℝ)) S.P z ∂S.P := by
  have hg : 1 / orderedAlpha none ≤ (1/2:ℝ) ∧ (1/2:ℝ) < 1 := by
    norm_num [orderedAlpha]
  obtain ⟨ρ,_,_,_,_,_,_,_,_,_,half⟩ := Native.physical none hg
  exact half (by norm_num [orderedAlpha,powerIndex]) (white_only (1/2) ρ none)

#check white
#print axioms white
#check white_low
#print axioms white_low
#check marked
#print axioms marked
#check marked_low
#print axioms marked_low
#check white_endpoint
#print axioms white_endpoint

end Actual
end DS5.RealRows.Front
