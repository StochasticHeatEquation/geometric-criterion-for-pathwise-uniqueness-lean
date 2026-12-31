import DS5R18Meshes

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

/-- The Gaussian branch only asks for the physical full-line positive
    evolution on the same mesh.  L15 supplies both signs and both readings. -/
def Tasks (γ ρ : ℝ) (i : Option Stable.Index) : Prop :=
  match i with
  | none => GaussianGap γ ρ
  | some j => MarkLocal j γ

theorem supply (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} (orderedAlpha i) γ M ρ G G') (job : Tasks γ ρ i) :
    Supply γ ρ i := by
  cases i with
  | none => exact free_supply hg p job
  | some j => exact mark_supply (j:=j) hg p job

theorem at_shape (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} (orderedAlpha i) γ M ρ G G')
    (hr : powerIndex (orderedAlpha i) γ + ρ < 1)
    (shape : ShapeAt (orderedAlpha i) γ) (job : Tasks γ ρ i) : Goal γ i :=
  shape_supply hg p hr shape (supply hg p job)

theorem at_dual (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} (orderedAlpha i) γ M ρ G G')
    (hr : powerIndex (orderedAlpha i) γ + ρ < 1)
    (dual : L29Shape.DualStatement) (job : Tasks γ ρ i) : Goal γ i :=
  dual_supply hg p hr dual (supply hg p job)

theorem at_low (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} (orderedAlpha i) γ M ρ G G')
    (hr : powerIndex (orderedAlpha i) γ + ρ < 1)
    (small : powerIndex (orderedAlpha i) γ ≤ Real.sqrt (3/2)-1/2)
    (job : Tasks γ ρ i) : Goal γ i :=
  at_shape hg p hr (fun high => (small.not_gt high).elim) job

theorem at_return (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} (orderedAlpha i) γ M ρ G G')
    (ret : ManyLog.Return.{v} (orderedAlpha i) γ τ)
    (hr : powerIndex (orderedAlpha i) γ + τ < 1)
    (dual : L29Shape.DualStatement) (job : Tasks γ ρ i) :
    ρ = τ ∧ Supply γ ρ i ∧ Goal γ i := by
  obtain ⟨eq,h⟩ := Growth19.same_window (ordered_ok hg) p ret
  have rows := supply hg p job
  exact ⟨eq,rows,dual_supply hg p (h.mpr hr) dual rows⟩

theorem physical (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    ∃ (ρ : ℝ) (H : Physical.FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{0} (orderedAlpha i) γ (orderedKernel.{0} i hg) ρ H G ∧
      rigidData.{0} i hg ρ H ∧
      (∀ r ∈ Ioo (0:ℝ) 1, SHEUnified.ZoomBridge.Literal.PaperSmoothing
        (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) r) ∧
      (Tasks γ ρ i → Supply γ ρ i) ∧
      (powerIndex (orderedAlpha i) γ + ρ < 1 →
        ShapeAt (orderedAlpha i) γ → Tasks γ ρ i → Goal γ i) ∧
      (powerIndex (orderedAlpha i) γ + ρ < 1 →
        L29Shape.DualStatement → Tasks γ ρ i → Goal γ i) ∧
      (powerIndex (orderedAlpha i) γ + ρ < 1 →
        powerIndex (orderedAlpha i) γ ≤ Real.sqrt (3/2)-1/2 → Tasks γ ρ i → Goal γ i) ∧
      (powerIndex (orderedAlpha i) γ ≤ 1/2 → Tasks γ ρ i → Goal γ i) := by
  obtain ⟨ρ,H,G,paper,rigid,sm⟩ := strict_fixed.{0} i hg
  refine ⟨ρ,H,G,paper,rigid,sm,supply hg paper,at_shape hg paper,at_dual hg paper,
    at_low hg paper,?_⟩
  intro hk
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3/2 by norm_num)
  have hn := Real.sqrt_nonneg (3/2)
  exact at_low hg paper (by linarith only [hk,rigid.1.2])
    (by nlinarith only [hk,hs,hn])

end DS5.RealRows.Front
