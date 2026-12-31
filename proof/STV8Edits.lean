import STV8Shared
import Unified.L15Boundary.RestartOrder

/-! The ordinary restart and the two actual edits imply the centered
joint reader law. No invariance assertion for a translated record is needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Theory07.Killing Unified.Local16.Strong Unified SheTheorem Unified.Local16
open SHEClosed.Joint (scaling)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Success.V8
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
set_option maxHeartbeats 1000000
universe v w z
open Local17.Physical (focus powerIndex)
open Dot03Bridge.ScaleScheme (pre pre_interval pre_bounded zoom)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Local17.Zoom (changed noise field)
open Local17.Zoom.Jump (scaledPRM)
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type} [MeasurableSpace E] {L L' : Measure E}
    {f g : Reader E} {α γ ξ x : ℝ} {U : Set ℝ}
open SHEUnified.PairFive.Restart
open Group17.StableArray (futureArray)
variable {A : Set Ω} {t : ℝ≥0} {X : Paths.Process Ω} {θ η : Ω → Ω} {N : Ω → E}
    {μ : State} {p : Paths.Field Ω}

omit m in
theorem path_of_values {X : Paths.Process Ω} {Z : Cad} {w : Ω}
    (h : ∀ s, X s w = Z.val s) : G23.JointLaw.path 0 X w = Z := by
  have cad : IsCadlag (fun s => X s w) := by rw [funext h]; exact Z.property
  apply Subtype.ext
  simp only [G23.JointLaw.path,cad,dite_eq_left]
  exact funext h

omit m in
theorem cut_zero (x : ℝ) (A : Set Ω) (X : Paths.Process Ω) (t : ℝ≥0) (θ : Ω → Ω) :
    centeredCut x A X t θ 0 = centerState x ∘ exitAt A X t θ := by
  funext w
  simp only [centeredCut,add_zero,Function.comp_apply,centerState,exitAt]

theorem edited_center (phy : Physical P F t μ X N L f) (e : Edit P F t N A θ) (x : ℝ) :
    ∀ᵐ w ∂P.restrict A, G23.JointLaw.path 0 (centeredCut x A X t θ) w =
      centerCad x (f (exitAt A X t θ w,N w)) := by
  filter_upwards [phy.edited e,ae_restrict_mem (F.le _ _ e.cut)] with w hw ha
  apply path_of_values
  intro s
  rw [centeredCut,indicator_of_mem ha]
  exact congrArg (centerState x) (hw.2 s).symm

theorem centered_joint [IsProbabilityMeasure L] [IsProbabilityMeasure L']
    (phy : Physical P F t μ X N L f) (one : Edit P F t N A θ) (two : Edit P F t N A η)
    (h : Translates x L f L' g) (hf : Measurable f) (hg : Measurable g) :
    let Xc := centeredCut x A X t θ
    let Yc := centeredCut x A X t η
    JointOnStart P (post F t) (record Xc Yc) A L' g (Xc 0) (Yc 0) := by
  intro Xc Yc B hb sub
  have h0 : post F t 0 = F t := (Shift.const F t 0).trans (by rw [add_zero])
  rw [h0] at hb
  have hu := one.exit_meas phy.exit
  have hv := two.exit_meas phy.exit
  have hx := hu.mono (F.le t) le_rfl
  have hy := hv.mono (F.le t) le_rfl
  have he := h.disintegrate hf hg (P.restrict B) hx hy
  rw [← phy.input.joint (F.le t) (hu.prodMk hv) hb,
    Measure.map_map (readBoth_meas hf) ((hx.prodMk hy).prodMk phy.input.meas),
    Measure.map_map (centerPair_meas x) ((readBoth_meas hf).comp
      ((hx.prodMk hy).prodMk phy.input.meas))] at he
  change (P.restrict B).map (record Xc Yc) =
    (((P.restrict B).map (fun w => (centeredCut x A X t θ 0 w,
      centeredCut x A X t η 0 w))).prod L').map (readBoth g)
  rw [cut_zero,cut_zero]
  refine Eq.trans ?_ he
  apply Measure.map_congr
  apply ae_mono (Measure.restrict_mono_set P sub)
  filter_upwards [edited_center phy one x,edited_center phy two x] with w hw hw'
  exact Prod.ext hw hw'

end DS5.Success.V8
#print axioms DS5.Success.V8.edited_center
#print axioms DS5.Success.V8.centered_joint
