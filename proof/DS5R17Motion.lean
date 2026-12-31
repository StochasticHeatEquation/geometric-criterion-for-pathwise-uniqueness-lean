import DS5R17Inverse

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

open DS5.WhitePush (up down score cell)
open DS5.Ordered
open DS5.Gate09 (selected)
open Unified.DotTakeover.Zoom (flag)
variable {X : Paths.Process (WhiteSpace W)} {τ : ℝ≥0} {y : ℝ} {w₁ : WhiteSpace W → ℝ}

variable (a₀ : Signal W X τ y w₁ k b A (s J) R p₀)
namespace Signal
open Group06.Disjoint
variable {small : s J ≤ 1/8}

set_option maxHeartbeats 900000

/-- The only unconstructed measure here is the positive killed tail. The
    full gap is computed from X and the inverse sign has no free path. -/
structure Dynamics (P : Measure Ω) (F : Filtration ℝ≥0 m) (τ : ℝ≥0)
    (M : Bool → ℝ≥0 → Ω → ℝ)
    (state : (ℝ≥0 → Ω → State) → Bool → Origin Ω K q J) where
  tail : ℝ≥0 → Ω → State
  mart : ∀ σ, Martingale (fun u : Icc τ (2:ℝ≥0) => M σ u.val)
    (interval (F) τ 2) (P)
  dom : ∀ r ∈ Icc τ 2, (state tail true).mass r ≤ᵐ[P] M true r
  adapted : ∀ r ∈ Icc τ 2, Measurable[F r]
    (fun z => ((state tail true).ν r z).toMeasure)
  localTest : ∀ σ, ∀ v ∈ Icc τ 2,
    LocalOn (P) (F) τ v ((state tail σ).test v)
  right : Right (P) τ 2 (state tail true).mass

end Signal
end DS5.RealRows
