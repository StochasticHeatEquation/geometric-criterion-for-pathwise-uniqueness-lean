import DS5R17Mark
import GrowthSupply19
import GrowthOriginal19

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
set_option maxHeartbeats 1600000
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

def ShapeAt (α γ : ℝ) : Prop :=
  Real.sqrt (3/2)-1/2 < powerIndex α γ → L29Shape.ShapeStatement α (α*γ)

def Supply (γ ρ : ℝ) (i : Option Stable.Index) : Prop :=
  match i with
  | none => ∀ μ : State, μ ≠ 0 → WhiteSupply.{0,0,0} γ ρ μ
  | some j => ∀ μ : State, μ ≠ 0 → MarkedSupply.{0,0,0} j γ ρ μ

theorem from_supply (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hr : powerIndex (orderedAlpha i) γ + ρ < 1)
    (gain : UnitGain.{0} (orderedAlpha i) γ)
    (raw : Supply γ ρ i) : Goal γ i := by
  cases i with
  | none => exact white_admissible_of_supply.{0,0,0} hg hr gain raw
  | some j => exact mark_admissible_of_supply.{0,0,0} (j:=j) hg hr gain raw

theorem shape_supply (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} (orderedAlpha i) γ M ρ G G')
    (hr : powerIndex (orderedAlpha i) γ + ρ < 1)
    (shape : ShapeAt (orderedAlpha i) γ)
    (raw : Supply γ ρ i) : Goal γ i :=
  from_supply hg hr (Growth19.unit (ordered_ok hg) p hr shape) raw

theorem dual_supply (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} (orderedAlpha i) γ M ρ G G')
    (hr : powerIndex (orderedAlpha i) γ + ρ < 1)
    (dual : L29Shape.DualStatement)
    (raw : Supply γ ρ i) : Goal γ i :=
  from_supply hg hr (Growth19.unit_dual dual (ordered_ok hg) p hr) raw

theorem mark_tables (hg : 1/j.val ≤ γ ∧ γ < 1)
    (job : MarkLocal j γ) : ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ :=
  fun μ _ => tables_of_sites (sites_of_marked hg job μ)

theorem mark_supply (hg : 1/j.val ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} j.val γ M ρ G G') (job : MarkLocal j γ) :
    Supply γ ρ (some j) :=
  L22Shape.tables_raw_supply (j:=j) hg p (mark_tables hg job)

theorem mark_at_return (hg : 1/j.val ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} j.val γ M ρ G G')
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hr : powerIndex j.val γ + τ < 1)
    (dual : L29Shape.DualStatement) (job : MarkLocal j γ) :
    ρ = τ ∧ Supply γ ρ (some j) ∧ Goal γ (some j) := by
  obtain ⟨eq,h,gain,rows⟩ := L22Shape.tables_gain_supply_dual (j:=j)
    hg p ret hr dual (mark_tables hg job)
  exact ⟨eq,rows,from_supply (i:=some j) hg h gain rows⟩

end DS5.RealRows.Front
