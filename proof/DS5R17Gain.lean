import DS5R17Local
import Unified.Gain37.Final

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
open Unified.Gain37 (Quantitative physical_unit_gain full_small Endpoint)

theorem ordered_ok {i : Option Stable.Index}
    (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    RootAux.Admissible (orderedAlpha i) γ := by
  cases i with
  | none => exact ⟨by change (1:ℝ) < 2; norm_num,le_rfl,hg.1,hg.2⟩
  | some j => exact ⟨j.property.1,j.property.2.le,hg.1,hg.2⟩

/-- Only in the upper part of the window do we use the two deterministic
    quantitative inequalities. They refer to the exact supplied exponent. -/
def NeedReturn (α γ ρ : ℝ) : Prop :=
  Real.sqrt (3/2) - 1/2 < powerIndex α γ → Quantitative α γ ρ

theorem physical_gain {M : Physical.Law} {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (ok : RootAux.Admissible α γ) (paper : PaperWitness.{w} α γ M ρ G G')
    (hr : powerIndex α γ + ρ < 1) (quant : NeedReturn α γ ρ) :
    Endpoint.{0} α γ := by
  rcases le_or_gt (powerIndex α γ) (Real.sqrt (3/2) - 1/2) with h|h
  · exact full_small ok paper h hr
  · exact physical_unit_gain ok paper hr (quant h)

theorem detection_at {i : Option Stable.Index} {M : Physical.Law}
    {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (paper : PaperWitness.{w} (orderedAlpha i) γ M ρ G G')
    (hr : powerIndex (orderedAlpha i) γ + ρ < 1)
    (quant : NeedReturn (orderedAlpha i) γ ρ)
    (job : LocalTasks γ ρ i) : Goal γ i :=
  at_local hg paper hr (physical_gain (ordered_ok hg) paper hr quant) job

theorem detection_low {i : Option Stable.Index} {M : Physical.Law}
    {G : Physical.FM → ℝ} {G' : Measure ℝ → ℝ}
    (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (paper : PaperWitness.{w} (orderedAlpha i) γ M ρ G G')
    (hr : powerIndex (orderedAlpha i) γ + ρ < 1)
    (small : powerIndex (orderedAlpha i) γ ≤ Real.sqrt (3/2) - 1/2)
    (job : LocalTasks γ ρ i) : Goal γ i :=
  detection_at hg paper hr (fun high => (small.not_gt high).elim) job

theorem physical_detection (i : Option Stable.Index)
    (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    ∃ (ρ : ℝ) (H : Physical.FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{0} (orderedAlpha i) γ (orderedKernel.{0} i hg) ρ H G ∧
      rigidData.{0} i hg ρ H ∧
      (∀ r ∈ Ioo (0:ℝ) 1, SHEUnified.ZoomBridge.Literal.PaperSmoothing
        (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) r) ∧
      (powerIndex (orderedAlpha i) γ + ρ < 1 →
        NeedReturn (orderedAlpha i) γ ρ → LocalTasks γ ρ i → Goal γ i) ∧
      (powerIndex (orderedAlpha i) γ ≤ 1/2 → LocalTasks γ ρ i → Goal γ i) := by
  obtain ⟨ρ,H,G,paper,rigid,sm⟩ := strict_fixed.{0} i hg
  refine ⟨ρ,H,G,paper,rigid,sm,detection_at hg paper,?_⟩
  intro hk
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3/2 by norm_num)
  have hn := Real.sqrt_nonneg (3/2)
  exact detection_low hg paper (by linarith only [hk,rigid.1.2]) (by nlinarith only [hk,hs,hn])

end DS5.RealRows
