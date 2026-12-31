import DS5R17Table
import Unified.Gain37.Receive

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

open Unified.Local17.Physical (orderedAlpha orderedKernel)

/-- The observable and completed noise sigma-field are expanded here so
    they remain visible in the final consumer. -/
def Goal (γ : ℝ) (i : Option Stable.Index) : Prop :=
  match i with
  | none =>
      ∀ μ : State, μ ≠ 0 →
        ∃ (S : Space.{0}) (W : WhiteNoise S.P S.ℱ)
          (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
            Gaussian.Solution W γ μ Y x ∧
              0 < ∫ z, condVar (whiteInput W)
                (fun ω => Real.arctan ((Y 2 ω).mass : ℝ)) S.P z ∂S.P
  | some j =>
      ∀ μ : State, μ ≠ 0 →
        ∃ (S : Space.{0}) (W : MarkedPRM j S.P S.ℱ)
          (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
            LocalSolution W γ μ Y x ∧
              0 < ∫ z, condVar (augment S.P (allCounts W))
                (fun ω => Real.arctan ((Y 2 ω).mass : ℝ)) S.P z ∂S.P

def Sites (γ ρ : ℝ) (i : Option Stable.Index) : Prop :=
  match i with
  | none => Evolve γ
  | some j => ∀ μ : State, μ ≠ 0 → Tables j γ ρ μ

/-- Given the common witness and its strict window, the only remaining
    stochastic inputs are the local dynamics and the ordered growth endpoint. -/
theorem at_witness {i : Option Stable.Index} {M : Physical.Law}
    {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (paper : PaperWitness.{w} (orderedAlpha i) γ M ρ G G')
    (hr : growthHeightExponent (orderedAlpha i) γ + ρ < 1)
    (endpoint : Unified.Gain37.Endpoint.{0} (orderedAlpha i) γ)
    (sites : Sites γ ρ i) : Goal γ i := by
  have gain : UnitGain.{0} (orderedAlpha i) γ :=
    Unified.Gain37.receive (ρ:=ρ) (fun _ => endpoint) hr
  cases i with
  | none => exact white_of_evolution hg paper hr gain sites
  | some j => exact marked_of_tables (j:=j) hg paper hr gain sites

end DS5.RealRows
