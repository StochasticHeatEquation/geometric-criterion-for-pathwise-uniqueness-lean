import CMFrozenWhite
import CMBoxThermal

/-! Actual Gaussian unedited box bounds from the boxed state on the weight event. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
universe w
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16
open G23.JointLaw (WhiteLaw)
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
open Unified.Local17 SHEUnified.Group11
open SHEUnified.Group11.Source (Z Prefix)
open scoped Unified.Conv

open Classical DS5.Physical
open DS5.Freeze (Averaged)
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
    [F.IsComplete P] [F.IsRightContinuous] {ξ γ q l L H : ℝ}
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws WhiteData} [IsMarkovKernel K] {r : Strong.Reader WhiteData}
    {h : ℝ≥0}

set_option maxHeartbeats 2500000 in
theorem unedited_white_box (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (heat : HeatBox L l H) (hl : 0 < l) (hl' : l ≤ H)
    (hq : 1 ≤ q) (hq' : q < 2) (μ : Strong.State) (s : ℝ≥0) (hh : 0 < h)
    {w : WhiteData → ℝ} (mw : Measurable[arrayPast W s] w) (x : ℝ)
    (box : ∀ᵐ ω ∂P, 0 < w (whiteRecord W ω) →
      Physical.focus h (Physical.powerIndex 2 γ) x (initialAt W r μ s ω) ∈ Local18.box L) :
    let k := Physical.powerIndex 2 γ
    let V := newWhite W s
    let g := initialAt W r μ s
    let X := fun t ω => solution r (g ω) (Couple.whiteCode V ω) t
    let f := atZoom W w h k x X
    ordinaryBox P F s {ω | 0 < w (whiteRecord W ω)} f q l (boxPower 2 γ q L) := by
  intro k V g X f
  let G := Shift.filtration (τ:=fun _ => s) (Strong.at_stop F s)
  let a := fun ω => (g ω,w (whiteRecord W ω))
  let v := ordinaryCode r h k x
  let E := {ω | 0 < w (whiteRecord W ω)}
  have e : G 0 = F s := by rw [show G 0 = F (s+0) from Shift.const F s 0,add_zero]
  have hw : Measurable[G 0] (w ∘ whiteRecord W) := by rw [e]; exact mw.comp (array_known W s)
  have ma : Measurable[G 0] a := (start_meas W hξ hγ hr μ s).prodMk hw
  have off (ω : Ω) (hn : ω ∉ E) : frozenField v (totalWhite V) (a ω) = 0 := by
    funext p
    exact if_neg (show ¬ 0 < (a ω).2 from hn)
  have b : CutBounds P G 0 E f q l (boxPower 2 γ q L) := by
    refine cut_pair ma (total_meas V) (independent_full V)
      (ordinaryCode_meas hr.measurable h k x) (ordinaryCode_nonneg _ _ _ _)
      hl.le hl' (boxPower_nonneg _ _ _ _) (zero_lt_one.trans_le hq) off ?_
    filter_upwards [box] with ω he hE
    exact white_box_fixed V hξ hγ hr heat hq hq' hh x (a ω) hE (he hE)
  obtain ⟨i,j,r⟩ := b
  obtain ⟨u,u'⟩ := box_sections i
  obtain ⟨v,v'⟩ := box_sections j
  refine ⟨u.and v,u',v',?_⟩
  unfold powerMean
  rw [box_average,box_average,←e]
  exact r

end DotCM.Mix
#check @DotCM.Mix.unedited_white_box
#print axioms DotCM.Mix.unedited_white_box
