import DS5V10Inputs
import DS5V10Growth

/-! Discharge the only ordered-growth input used by R13. The gain
    hypothesis is exactly SHEUnified.DC30.UnitGain at the original
    duration two. The room parameters precede the entire ordered pair. -/
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Unified.Local16 Unified.Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEUnified.DC30
open scoped NNReal ENNReal
namespace DS5.V10
set_option maxHeartbeats 3000000
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

open Unified.Local16.Strong (State Fixed)
open Unified.Theory07.Killing (s s_pos)
open DS5.Success (admissibleStart)
open DS5.Ordered (PhysicalGrowth PhysicalTube WhiteEstimate MarkEstimate gapMass Ordered)
open G23.JointLaw (Space)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
variable {j : Stable.Index} {H R d c' : ℝ}
  {x y : State} {π : Measure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

variable {ρ : ℝ}

def SchemeEstimate (b : Fixed α) (γ : ℝ) (x y : State) (d : ℝ)
    (J : ℕ) (H R : ℝ) : Prop :=
  ∀ (S : Space.{0}) (Z : ClockRoot.Driver S.P S.ℱ α)
    (X Y : Paths.Process S.Ω) (u v : Paths.Field S.Ω),
    SchemePath Z b.scheme γ x X u → SchemePath Z b.scheme γ y Y v →
      Ordered S.P X Y → PhysicalTube S.P X Y d J H R

theorem scheme_growth
    (ha : 1 < α) (ha' : α ≤ 2) (hg : 1/α ≤ γ) (hg' : γ < 1)
    (hr : growthHeightExponent α γ + ρ < 1)
    (hc : 0 < c) (hC : 0 < C) (hH : growthHeightExponent α γ + 1/2 < H)
    (gain : UnitGain.{0} α γ) :
    PhysicalGrowth (SchemeEstimate (α:=α)) γ c C (growthHeightExponent α γ) H := by
  let c₀ := min c C / 2
  have hc₀ : 0 < c₀ := half_pos (lt_min hc hC)
  have hl : c₀ ≤ c := (half_le_self (lt_min hc hC).le).trans (min_le_left ..)
  have hu : c₀ < C := (half_lt_self (lt_min hc hC)).trans_le (min_le_right ..)
  obtain ⟨U,hU,ok⟩ := windowOfLogGain.{0} ha ha' hg hg' hr hc₀ hu hH
    (show (0:ℝ)<1/4 by norm_num) (fun _ => gain)
  obtain ⟨J₀,hJ₀⟩ := eventually_atTop.1 ok
  refine ⟨U,s J₀,zero_lt_one.trans_le hU,s_pos J₀,?_⟩
  intro J hj
  obtain ⟨η,R,hη,hR,win⟩ := hJ₀ J (mesh_bound hj)
  refine ⟨η,R+1,hη,by positivity,?_⟩
  intro b hξ hA x y d π init S Z X Y u v hx hy ho
  let z := asCase Z b hx hy ho hl init
  have a : Set.Icc (-R) R ⊆ z.A :=
    (Set.Icc_subset_Icc (by linarith : -(R+1) ≤ -R) (by linarith : R ≤ R+1)).trans hA
  exact at_mass (P:=S.P) (X:=X) (Y:=Y) (d:=d) (J:=J) (H:=H) (R:=U)
    (win z hξ a).2

theorem white_growth
    (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hr : growthHeightExponent 2 γ + ρ < 1)
    (hc : 0 < c) (hC : 0 < C) (hH : growthHeightExponent 2 γ + 1/2 < H)
    (gain : UnitGain.{0} 2 γ) :
    PhysicalGrowth WhiteEstimate γ c C (growthHeightExponent 2 γ) H := by
  obtain ⟨U,h,hU,hh,small⟩ := scheme_growth (by norm_num : 1 < (2:ℝ)) le_rfl hg hg' hr hc hC hH gain
  refine ⟨U,h,hU,hh,?_⟩
  intro J hj
  obtain ⟨η,R,hη,hR,step⟩ := small J hj
  refine ⟨η,R,hη,hR,?_⟩
  intro b hξ hA x y d π init S Z X Y u v hx hy ho
  exact step b hξ hA x y d π init S (.white Z) X Y u v hx hy ho

theorem mark_growth
    (hg : 1/j.val ≤ γ) (hg' : γ < 1)
    (hr : growthHeightExponent j.val γ + ρ < 1)
    (hc : 0 < c) (hC : 0 < C) (hH : growthHeightExponent j.val γ + 1/2 < H)
    (gain : UnitGain.{0} j.val γ) :
    PhysicalGrowth (MarkEstimate j) γ c C (growthHeightExponent j.val γ) H := by
  obtain ⟨U,h,hU,hh,small⟩ := scheme_growth j.property.1 j.property.2.le hg hg' hr hc hC hH gain
  refine ⟨U,h,hU,hh,?_⟩
  intro J hj
  obtain ⟨η,R,hη,hR,step⟩ := small J hj
  refine ⟨η,R,hη,hR,?_⟩
  intro b hξ hA x y d π init S Z X Y u v hx hy ho
  exact step b hξ hA x y d π init S (.marked Z) X Y u v hx hy ho

#print axioms scheme_growth
#print axioms white_growth
#print axioms mark_growth
end DS5.V10
