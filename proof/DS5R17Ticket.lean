import DS5R17Signal
import DS5GateWhiteRows09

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

theorem physicalT_eq (τ : ℝ≥0) (y h : ℝ) :
    DS5.Gate09.physicalT W unitLaw (τ-h.toNNReal) h.toNNReal y =
      up W unitLaw τ y h := rfl

theorem eligible_eq {v : Label h → WhiteSpace W → ℝ} :
    Eligible (history W unitLaw) X v k β L B C N =
      DS5.Gate09.Eligible (history W unitLaw) X v k β L B C N := rfl

def Signals (γ L B C ξ₀ b A R p₀ : ℝ) : Prop :=
  let k := growthHeightExponent 2 γ
  ∀ (N J : ℕ), 1 ≤ N → B^N = s J →
    ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] (W : WhiteNoise P F)
      {μ : State} {X : Paths.Process (WhiteSpace W)} {u : Paths.Field (WhiteSpace W)}
      (reg : Fixed 2) {β : ℝ},
      WhitePath (driver W unitLaw) reg.scheme γ μ X u →
      Room reg (ξ₀ * (s J)^k) 1 →
      ∀ {w : Label (s J) → WhiteSpace W → ℝ},
        Eligible (history W unitLaw) X w k β L B C N →
      ∀ {q K : ℝ} (_ : ℝ), 2 < q → 0 < K → ∀ i : labels (s J), Nonempty (Signal W X i.val.1.toNNReal i.val.2
        (byLabel (s_pos J) w i) k b A (s J) R p₀)

theorem physical_tickets (hL : 0 < L) (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hb : 0 < B) (hb' : B < 1) (hc : 0 < C) :
    ∃ ξ₀ b A₀ R p₀ : ℝ, 0 < ξ₀ ∧ 0 < b ∧ 0 < A₀ ∧ 0 < R ∧ 0 < p₀ ∧
      ∀ A ≥ A₀, Signals γ L B C ξ₀ b A R p₀ := by
  obtain ⟨q',lo,hi⟩ := exists_between (show 2*γ < 2 by linarith [hg.2])
  obtain ⟨ξ₀,d,A₀,R,p₀,hξ,hd,ha,hr,hp,run⟩ :=
    DS5.Gate09.white_tickets.{0,0,0} hL hg.1 hg.2 lo hi hb hb' hc
  refine ⟨ξ₀,d,A₀,R,p₀,hξ,hd,ha,hr,hp,?_⟩
  intro A hA N J hn clk Ω m P pr F fc rc W μ X u reg β sol room w e q K H hq hk i
  have paid : DS5.Gate09.Eligible (history W unitLaw) X w
      (growthHeightExponent 2 γ) β L B C N := e
  obtain ⟨hp',data⟩ := run N hn clk.symm W unitLaw reg hA sol room paid
    (H:=H) C R hq hk (s_pos J) i
  let p := DS5.Gate09.seed (law W unitLaw) q H K hp' paid (s_pos J) i
  obtain ⟨_,Δ,mΔ,inc,_,S,mc,onS,lower,_⟩ := data
  refine ⟨⟨p.tx,p.wm,p.wb,S,mc,Δ,mΔ,inc,?_,lower⟩⟩
  filter_upwards [ae_restrict_mem ((history W unitLaw).le _ _ mc),
      ae_restrict_of_ae onS] with z hz he
  have f := (he hz).1
  exact ⟨f.1,f.2.2⟩

end DS5.RealRows
