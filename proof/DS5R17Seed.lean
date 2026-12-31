import DS5R17Gain
import DS5GateS25Family09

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
set_option maxHeartbeats 520000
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
open DS5.Config (driver probLaw Sample)
open DS5.V10 SHEUnified.Group12 SHEUnified.DC30
open Unified.Local17
variable {J : ℕ} {ε : ℝ} {he : 0 < ε}


open DS5.Ordered Group06.Disjoint
open DS5.Push (upper)
open DS5.Gate09 (selected)
variable {τ : ℝ≥0} {y : ℝ} {X : Paths.Process (Sample j)}
    {w₁ : Sample j → ℝ} {reg : Fixed j.val} {u₀ : Paths.Field (Sample j)}

structure MarkData (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (τ : ℝ≥0) (y : ℝ) (w₁ : Ω → ℝ)
    (θ : Ω → Ω) (active : Set Ω) (h k b A p₀ : ℝ) where
  tx : (5:ℝ)/4 ≤ τ ∧ (τ:ℝ) ≤ 3/2 ∧ |y| ≤ 1
  wm : Measurable[F (τ - h.toNNReal)] w₁
  wb : ∀ᵐ z ∂P, 0 ≤ w₁ z ∧ w₁ z ≤ h^(k+1/2)
  cut : Set Ω
  mc : MeasurableSet[F τ] cut
  inside : cut ⊆ active
  Δ : Ω → State
  mΔ : Measurable[F τ] Δ
  good : ∀ᵐ z ∂P.restrict cut,
    0 < w₁ z ∧ X τ (θ z) = X τ z + Δ z ∧
    b * h^(k+1/2) ≤ total (Δ z) ∧ total (Δ z) ≤ A * h^(k+1/2) ∧
    Profile y k A h (Δ z) (X τ z)
  early : ∀ᵐ z ∂P, 0 < w₁ z → p₀ ≤ P[cut.indicator (fun _ => (1:ℝ)) | F (τ-h.toNNReal)] z

abbrev MarkSignal (j : Stable.Index) (X : Paths.Process (Sample j)) (τ : ℝ≥0) (y : ℝ)
    (w₁ : Sample j → ℝ) (J : ℕ) (k b A p₀ : ℝ) {ε : ℝ} (he : 0 < ε) :=
  MarkData (probLaw j) (DS5.Config.F j) X τ y w₁
    (upper j τ y ε (s J) he (s_pos J)).transform
    (upper j τ y ε (s J) he (s_pos J)).active (s J) k b A p₀

namespace MarkSignal
variable (z : MarkSignal j X τ y w₁ J k b A p₀ he)

def path (hk : 0 < K) (small : s J ≤ 1/8) (q : ℝ)
    (tail : ℝ≥0 → Sample j → State) : Origin (Sample j) K q J :=
  ⟨τ,y,z.tx,z.cut.indicator z.Δ,fun r => z.cut.indicator (tail r),hk,small⟩

def balance : ℝ≥0 → Sample j → ℝ :=
  Sign.full z.cut (upper j τ y ε (s J) he (s_pos J)).transform X

theorem initial_meas : Measurable[DS5.Config.F j τ] (z.cut.indicator z.Δ) :=
  z.mΔ.indicator z.mc

def opening (hk : 0 < K) (small : s J ≤ 1/8) (q : ℝ)
    (tail : ℝ≥0 → Sample j → State)
    (pos : Signal.PositiveData (probLaw j) (DS5.Config.F j) τ z.balance
      (z.path hk small q tail)) :
    Sign.Positive X (z.path hk small q tail) he (k+1/2) A k b p₀ where
  w := w₁
  wm := z.wm
  wb := z.wb
  cut := z.cut
  mc := z.mc
  inside := z.inside
  good := by
    filter_upwards [ae_restrict_mem ((DS5.Config.F j).le _ _ z.mc), z.good] with ω hω h
    change 0 < w₁ ω ∧ X τ ((upper j τ y ε (s J) he (s_pos J)).transform ω) =
        X τ ω + z.cut.indicator z.Δ ω ∧
      b * (s J)^(k+1/2) ≤ total (z.cut.indicator z.Δ ω) ∧
      total (z.cut.indicator z.Δ ω) ≤ A * (s J)^(k+1/2) ∧
      Profile y k A (s J) (z.cut.indicator z.Δ ω) (X τ ω)
    rwa [indicator_of_mem hω]
  early := z.early
  dom := pos.dom
  adapted := pos.adapted
  localTest := pos.localTest
  rc := pos.right

end MarkSignal

end DS5.RealRows
