import DS5R19Marked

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


namespace Native


/-- Only the Gaussian case needs a full-line positive evolution. -/
def WhiteOnly (γ ρ : ℝ) (i : Option Stable.Index) : Prop := i = none → GaussianGap γ ρ

theorem raw (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} (orderedAlpha i) γ M ρ G G') (job : WhiteOnly γ ρ i) :
    Supply γ ρ i := by
  cases i with
  | none => exact free_supply hg p (job rfl)
  | some j => exact supply (j:=j) hg p

theorem at_shape (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} (orderedAlpha i) γ M ρ G G')
    (hr : powerIndex (orderedAlpha i) γ + ρ < 1)
    (shape : ShapeAt (orderedAlpha i) γ) (job : WhiteOnly γ ρ i) : Goal γ i :=
  shape_supply hg p hr shape (raw hg p job)

theorem at_dual (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} (orderedAlpha i) γ M ρ G G')
    (hr : powerIndex (orderedAlpha i) γ + ρ < 1)
    (dual : L29Shape.DualStatement) (job : WhiteOnly γ ρ i) : Goal γ i :=
  dual_supply hg p hr dual (raw hg p job)

theorem at_low (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} (orderedAlpha i) γ M ρ G G')
    (hr : powerIndex (orderedAlpha i) γ + ρ < 1)
    (small : powerIndex (orderedAlpha i) γ ≤ Real.sqrt (3/2)-1/2)
    (job : WhiteOnly γ ρ i) : Goal γ i :=
  at_shape hg p hr (fun high => (small.not_gt high).elim) job

theorem at_return (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} (orderedAlpha i) γ M ρ G G')
    (ret : ManyLog.Return.{v} (orderedAlpha i) γ τ)
    (hr : powerIndex (orderedAlpha i) γ + τ < 1)
    (dual : L29Shape.DualStatement) (job : WhiteOnly γ ρ i) :
    ρ = τ ∧ Supply γ ρ i ∧ Goal γ i := by
  obtain ⟨eq,h⟩ := Growth19.same_window (ordered_ok hg) p ret
  have rows := raw hg p job
  exact ⟨eq,rows,dual_supply hg p (h.mpr hr) dual rows⟩

theorem physical (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    ∃ (ρ : ℝ) (H : Physical.FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{0} (orderedAlpha i) γ (orderedKernel.{0} i hg) ρ H G ∧
      rigidData.{0} i hg ρ H ∧
      (∀ r ∈ Ioo (0:ℝ) 1, SHEUnified.ZoomBridge.Literal.PaperSmoothing
        (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) r) ∧
      (WhiteOnly γ ρ i → Supply γ ρ i) ∧
      (powerIndex (orderedAlpha i) γ + ρ < 1 →
        ShapeAt (orderedAlpha i) γ → WhiteOnly γ ρ i → Goal γ i) ∧
      (powerIndex (orderedAlpha i) γ + ρ < 1 →
        L29Shape.DualStatement → WhiteOnly γ ρ i → Goal γ i) ∧
      (powerIndex (orderedAlpha i) γ + ρ < 1 →
        powerIndex (orderedAlpha i) γ ≤ Real.sqrt (3/2)-1/2 → WhiteOnly γ ρ i → Goal γ i) ∧
      (powerIndex (orderedAlpha i) γ ≤ 1/2 → WhiteOnly γ ρ i → Goal γ i) := by
  obtain ⟨ρ,H,G,paper,rigid,sm⟩ := strict_fixed.{0} i hg
  refine ⟨ρ,H,G,paper,rigid,sm,raw hg paper,at_shape hg paper,at_dual hg paper,
    at_low hg paper,?_⟩
  intro hk
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3/2 by norm_num)
  have hn := Real.sqrt_nonneg (3/2)
  exact at_low hg paper (by linarith only [hk,rigid.1.2])
    (by nlinarith only [hk,hs,hn])

theorem marked_physical (j : Stable.Index) (hg : 1/j.val ≤ γ ∧ γ < 1) :
    ∃ (ρ : ℝ) (H : Physical.FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{0} j.val γ (orderedKernel.{0} (some j) hg) ρ H G ∧
      rigidData.{0} (some j) hg ρ H ∧
      (∀ r ∈ Ioo (0:ℝ) 1, SHEUnified.ZoomBridge.Literal.PaperSmoothing
        (orderedKernel.{0} (some j) hg) (powerIndex j.val γ) r) ∧
      Supply γ ρ (some j) ∧
      (powerIndex j.val γ + ρ < 1 → ShapeAt j.val γ → Goal γ (some j)) ∧
      (powerIndex j.val γ + ρ < 1 → L29Shape.DualStatement → Goal γ (some j)) ∧
      (powerIndex j.val γ + ρ < 1 →
        powerIndex j.val γ ≤ Real.sqrt (3/2)-1/2 → Goal γ (some j)) ∧
      (powerIndex j.val γ ≤ 1/2 → Goal γ (some j)) := by
  obtain ⟨ρ,H,G,paper,rigid,sm⟩ := strict_fixed.{0} (some j) hg
  refine ⟨ρ,H,G,paper,rigid,sm,supply (j:=j) hg paper,marked (j:=j) hg paper,
    marked_dual (j:=j) hg paper,marked_low (j:=j) hg paper,?_⟩
  intro hk
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3/2 by norm_num)
  have hn := Real.sqrt_nonneg (3/2)
  have hb : ρ < 1/2 := rigid.1.2
  exact marked_low (j:=j) hg paper (by linarith only [hk,hb])
    (by nlinarith only [hk,hs,hn])

theorem marked_literal (j : Stable.Index) (hg : 1/j.val ≤ γ ∧ γ < 1)
    (low : powerIndex j.val γ ≤ 1/2) :
      ∀ μ : State, μ ≠ 0 →
        ∃ (S : Space.{0}) (W : MarkedPRM j S.P S.ℱ)
          (Y : Paths.Process S.Ω) (x : Paths.Field S.Ω),
            LocalSolution W γ μ Y x ∧
              0 < ∫ z, condVar (augment S.P (allCounts W))
                (fun ω => Real.arctan ((Y 2 ω).mass : ℝ)) S.P z ∂S.P := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hl⟩ := marked_physical j hg
  exact hl low

theorem marked_return (hg : 1/j.val ≤ γ ∧ γ < 1)
    (p : PaperWitness.{w} j.val γ M ρ G G')
    (ret : ManyLog.Return.{v} j.val γ τ)
    (hr : powerIndex j.val γ + τ < 1)
    (shape : ShapeAt j.val γ) :
    ρ = τ ∧ Supply γ ρ (some j) ∧ Goal γ (some j) := by
  obtain ⟨eq,h⟩ := Growth19.same_window (ordered_ok (i:=some j) hg) p ret
  exact ⟨eq,supply hg p,marked hg p (h.mpr hr) shape⟩

#print axioms raw
#check raw
#print axioms at_shape
#check at_shape
#print axioms at_dual
#check at_dual
#print axioms at_low
#check at_low
#print axioms at_return
#check at_return
#print axioms physical
#check physical
#print axioms marked_physical
#check marked_physical
#print axioms marked_literal
#check marked_literal
#print axioms marked_return
#check marked_return

#print DS5.RealRows.Goal
end Native
end DS5.RealRows.Front
