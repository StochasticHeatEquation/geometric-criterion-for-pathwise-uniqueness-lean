import DS5R17GScale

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
set_option maxHeartbeats 590000
set_option synthInstance.maxHeartbeats 62000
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

/-- One local exit event for the positive editing direction. The physical path
    has not yet been killed. All random data refer to the original record. -/
structure InputData (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (τ : ℝ≥0) (y : ℝ) (w₁ : Ω → ℝ) (θ : Ω → Ω) (Z : Ω → ℝ) (k b A h R p₀ : ℝ) where
  tx : (5:ℝ)/4 ≤ τ ∧ (τ:ℝ) ≤ 3/2 ∧ |y| ≤ 1
  wm : Measurable[F (τ-h.toNNReal)] w₁
  wb : ∀ᵐ z ∂P, 0 ≤ w₁ z ∧ w₁ z ≤ h^(k+1/2)
  S : Set (Ω)
  mc : MeasurableSet[F τ] S
  Δ : Ω → State
  mΔ : Measurable[F τ] Δ
  increment : ∀ᵐ z ∂P, 0 < w₁ z →
    X τ (θ z) = X τ z + Δ z
  event : ∀ᵐ z ∂(P).restrict S, 0 < w₁ z ∧
    b*h^(k+1/2) ≤ total (Δ z) ∧ total (Δ z) ≤ A*h^(k+1/2) ∧
    Profile y k A h (Δ z) (X τ z) ∧ |Z z| ≤ R
  gate : ∀ᵐ z ∂P, 0 < w₁ z →
    p₀ ≤ (P)[flag S | F (τ-h.toNNReal)] z


end DS5.RealRows
