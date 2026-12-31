import GrowthSupply19
import L18A28Historical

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

open DS5.V10 SHEUnified.Group12 SHEUnified.DC30
open Unified.Local17


namespace L22Historical
open SHEUnified.DC30
variable {τ : ℝ}
theorem white_gain_supply {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (ret : ManyLog.Return.{v} 2 γ τ)
    (hk : Physical.powerIndex 2 γ + τ < 1)
    (rows : ∀ μ : State, μ ≠ 0 → WhiteFinite.{u} γ ρ μ) :
    ρ = τ ∧ growthHeightExponent 2 γ + ρ < 1 ∧ UnitGain.{0} 2 γ ∧
    (∀ μ : State, μ ≠ 0 → WhiteSupply.{u,0,u} γ ρ μ) :=
  L22Shape.white_gain_supply_dual hg witness ret hk L18Link19.Delivery.original_dual rows

theorem white_actual {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} 2 γ M ρ G G')
    (hr : growthHeightExponent 2 γ + ρ < 1)
    (rows : ∀ μ : State, μ ≠ 0 → WhiteFinite.{u} γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{u}) (W : WhiteNoise S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          Gaussian.Solution W γ μ Y x ∧ detected S.P (whiteInput W) Y :=
  L22Shape.white_actual_dual hg witness hr L18Link19.Delivery.original_dual rows

theorem marked_gain_supply {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(j.val:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hk : Physical.powerIndex j.val γ + τ < 1)
    (rows : ∀ μ : State, μ ≠ 0 → MarkedFinite.{u} j γ ρ μ) :
    ρ = τ ∧ growthHeightExponent j.val γ + ρ < 1 ∧ UnitGain.{0} j.val γ ∧
    (∀ μ : State, μ ≠ 0 → MarkedSupply.{u,0,u} j γ ρ μ) :=
  L22Shape.marked_gain_supply_dual hg witness ret hk L18Link19.Delivery.original_dual rows

theorem marked_actual {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/(j.val:ℝ) ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (hr : growthHeightExponent j.val γ + ρ < 1)
    (rows : ∀ μ : State, μ ≠ 0 → MarkedFinite.{u} j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{u}) (W : MarkedPRM j S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          LocalSolution W γ μ Y x ∧ detected S.P (augment S.P (allCounts W)) Y :=
  L22Shape.marked_actual_dual hg witness hr L18Link19.Delivery.original_dual rows

theorem tables_gain_supply {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/j.val ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hk : Physical.powerIndex j.val γ + τ < 1)
    (rows : ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ) :
    ρ = τ ∧ growthHeightExponent j.val γ + ρ < 1 ∧ UnitGain.{0} j.val γ ∧
    (∀ μ : State, μ ≠ 0 → MarkedSupply.{0,0,0} j γ ρ μ) :=
  L22Shape.tables_gain_supply_dual hg witness ret hk L18Link19.Delivery.original_dual rows

theorem tables_actual {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/j.val ≤ γ ∧ γ < 1)
    (witness : PaperWitness.{w} j.val γ M ρ G G')
    (hr : growthHeightExponent j.val γ + ρ < 1)
    (rows : ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ) :
    ∀ μ : State, μ ≠ 0 →
      ∃ (S : Space.{0}) (W : MarkedPRM j S.P S.ℱ)
        (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
          LocalSolution W γ μ Y x ∧ detected S.P (augment S.P (allCounts W)) Y :=
  L22Shape.tables_actual_dual hg witness hr L18Link19.Delivery.original_dual rows

end L22Historical
end DS5.RealRows
end

#check @DS5.RealRows.L22Historical.white_gain_supply
#print axioms DS5.RealRows.L22Historical.white_gain_supply
#check @DS5.RealRows.L22Historical.white_actual
#print axioms DS5.RealRows.L22Historical.white_actual
#check @DS5.RealRows.L22Historical.marked_gain_supply
#print axioms DS5.RealRows.L22Historical.marked_gain_supply
#check @DS5.RealRows.L22Historical.marked_actual
#print axioms DS5.RealRows.L22Historical.marked_actual
#check @DS5.RealRows.L22Historical.tables_gain_supply
#print axioms DS5.RealRows.L22Historical.tables_gain_supply
#check @DS5.RealRows.L22Historical.tables_actual
#print axioms DS5.RealRows.L22Historical.tables_actual
