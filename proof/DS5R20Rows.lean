import DS5R19Original
import STV8GaussianReady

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


/-- The physical Gaussian construction inhabits the exact R18 obligation. -/
theorem gaussian (γ ρ : ℝ) : GaussianGap γ ρ :=
  gaussian_ready γ ρ

theorem white_only (γ ρ : ℝ) (i : Option Stable.Index) : Native.WhiteOnly γ ρ i :=
  fun _ => gaussian γ ρ

theorem rows (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} (orderedAlpha i) γ M ρ G G') : Supply γ ρ i :=
  Native.raw hg p (white_only γ ρ i)

theorem rows_at_return (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} (orderedAlpha i) γ τ) : Supply γ τ i := by
  obtain ⟨ρ,H,G,p,_,_⟩ := strict_fixed.{0} i hg
  obtain ⟨eq,_⟩ := Growth19.same_window (ordered_ok hg) p ret
  exact eq ▸ rows i hg p

theorem detect (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} (orderedAlpha i) γ τ)
    (hr : powerIndex (orderedAlpha i) γ + τ < 1)
    (high : Real.sqrt (3/2)-1/2 < powerIndex (orderedAlpha i) γ →
      L29Shape.ShapeStatement (orderedAlpha i) (orderedAlpha i*γ)) : Goal γ i :=
  Native.original i hg ret hr high (white_only γ τ i)

theorem detect_dual (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} (orderedAlpha i) γ τ)
    (hr : powerIndex (orderedAlpha i) γ + τ < 1)
    (dual : L29Shape.DualStatement) : Goal γ i :=
  Native.original_dual i hg ret hr dual (white_only γ τ i)

theorem detect_low (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (ret : ManyLog.Return.{v} (orderedAlpha i) γ τ)
    (hr : powerIndex (orderedAlpha i) γ + τ < 1)
    (small : powerIndex (orderedAlpha i) γ ≤ Real.sqrt (3/2)-1/2) : Goal γ i :=
  detect i hg ret hr (fun high => (small.not_gt high).elim)

theorem physical (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    ∃ (ρ : ℝ) (H : Physical.FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{0} (orderedAlpha i) γ (orderedKernel.{0} i hg) ρ H G ∧
      rigidData.{0} i hg ρ H ∧
      (∀ r ∈ Ioo (0:ℝ) 1, SHEUnified.ZoomBridge.Literal.PaperSmoothing
        (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) r) ∧
      Supply γ ρ i ∧
      (powerIndex (orderedAlpha i) γ + ρ < 1 →
        ShapeAt (orderedAlpha i) γ → Goal γ i) ∧
      (powerIndex (orderedAlpha i) γ + ρ < 1 →
        L29Shape.DualStatement → Goal γ i) ∧
      (powerIndex (orderedAlpha i) γ + ρ < 1 →
        powerIndex (orderedAlpha i) γ ≤ Real.sqrt (3/2)-1/2 → Goal γ i) := by
  obtain ⟨ρ,H,G,p,rigid,sm,rs,sh,du,lo,_⟩ := Native.physical i hg
  have job := white_only γ ρ i
  exact ⟨ρ,H,G,p,rigid,sm,rs job,fun h a => sh h a job,fun h a => du h a job,
    fun h a => lo h a job⟩

#check gaussian
#print axioms gaussian
#check white_only
#print axioms white_only
#check rows
#print axioms rows
#check rows_at_return
#print axioms rows_at_return
#check detect
#print axioms detect
#check detect_dual
#print axioms detect_dual
#check detect_low
#print axioms detect_low
#check physical
#print axioms physical

end Actual
end DS5.RealRows.Front
