import DS5R17Charts
import DS5R17Loc
import DS5R17Flow
import STV8SiteEquation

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
variable {small : s J ≤ 1/8}

open DS5.WhitePush (Change changes)
open DS5.Success.V8 (pullMass)
open Group06.Disjoint
set_option maxHeartbeats 1400000

theorem changes_at (small : s J ≤ 1/8) :
    let θ := up W unitLaw τ y (s J)
    let η := down W unitLaw τ y (s J)
    Nonempty (Change (law W unitLaw) (history W unitLaw) τ a₀.S η θ) ∧
    Nonempty (Change (law W unitLaw) (history W unitLaw) τ (a₀.mask false) θ η) := by
  have ht : (s J).toNNReal ≤ τ := Real.toNNReal_le_iff_le_coe.mpr (by linarith [a₀.tx.1])
  obtain ⟨pos,_,time⟩ := WhitePush.cell_times y (s_pos J) ht
  exact changes W unitLaw pos time a₀.mc (a₀.event.mono fun _ h => h.2.2.2.2)

theorem balance_pos (r : ℝ≥0) (hr : τ ≤ r) :
    a₀.balance true r = Sign.full a₀.S (up W unitLaw τ y (s J)) X r := by
  funext z
  have e := Sign.full_gap a₀.S (up W unitLaw τ y (s J)) X τ z (r-τ)
  rw [tsub_add_cancel_of_le hr] at e
  exact e.symm

theorem balance_neg :
    a₀.balance false =
      pullMass (a₀.mask false) (down W unitLaw τ y (s J)) (a₀.balance true) := by
  funext r z
  by_cases e : z ∈ a₀.mask false
  · rw [balance_inverse,pullMass,indicator_of_mem e]
  · simp only [balance, Bool.false_eq_true,if_false,if_true,gapAt,afterCut,
      indicator_of_notMem e,sub_self,pullMass]

theorem full_mart {x : Paths.Field (WhiteSpace W)} {reg : Fixed 2}
    (sol : WhitePath (driver W unitLaw) reg.scheme γ μ X x)
    (small : s J ≤ 1/8) (σ : Bool) :
    Martingale (fun u : Icc τ (2:ℝ≥0) => a₀.balance σ u.val)
      (interval (history W unitLaw) τ 2) (law W unitLaw) := by
  obtain ⟨⟨c⟩,⟨d⟩⟩ := a₀.changes_at small
  have h := Sign.white_amount sol τ 2
  have pos : Martingale (fun u : Icc τ (2:ℝ≥0) => a₀.balance true u.val)
      (interval (history W unitLaw) τ 2) (law W unitLaw) := by
    have e : (fun u : Icc τ (2:ℝ≥0) => a₀.balance true u.val) =
        (fun u : Icc τ (2:ℝ≥0) => Sign.full a₀.S (up W unitLaw τ y (s J)) X u.val) :=
      funext fun u => a₀.balance_pos _ u.property.1
    rw [e]
    exact (c.mart (Z:=Sign.amount X) h).sub
      ((Sign.identity a₀.mc).mart (Z:=Sign.amount X) h)
  cases σ
  · rw [balance_neg]
    exact d.mart (Z:=a₀.balance true) pos
  · exact pos

end Signal
end DS5.RealRows
