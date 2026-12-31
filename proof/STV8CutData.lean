import STV8TrialMass

/-! Read the translated paths on a restricted event. Only the actual
edits and measurable start data from detection are used. -/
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
open SHEUnified.PairFive.Repair
variable {J : ℕ} {q H c C K k R d : ℝ} {u : ℝ≥0}

omit m in
theorem centered_gap (x : ℝ) (A : Set Ω) (X : Paths.Process Ω) (t : ℝ≥0)
    (θ η : Ω → Ω) (v : ℝ≥0) (w : Ω) :
    gap (centeredCut x A X t θ) (centeredCut x A X t η) v w = gapAt A X t θ η v w := by
  unfold gap massDifference gapAt total afterCut
  rw [centeredCut_mass,centeredCut_mass]

theorem center_exit_meas (phy : Physical P F t μ X N L f) (e : Edit P F t N A θ) (x : ℝ) :
    Measurable[post F t 0] (centeredCut x A X t θ 0) := by
  rw [cut_zero,show post F t 0 = F t from (Shift.const F t 0).trans (by rw [add_zero])]
  exact (center_cont x).measurable.comp (e.exit_meas phy.exit)

theorem edited_read [F.IsComplete P] (phy : Physical P F t μ X N L f)
    (e : Edit P F t N A θ) (hf : Measurable f) (x : ℝ) :
    Measurable (G23.JointLaw.path 0 (centeredCut x A X t θ)) ∧
    ∀ᵐ w ∂P, ∀ v, (G23.JointLaw.path 0 (centeredCut x A X t θ) w).val v =
      centeredCut x A X t θ v w := by
  classical
  let zeroP : Cad := ⟨fun _ => 0,IsCadlag.const⟩
  let Z : Ω → Cad := fun w => if w ∈ A then centerCad x (f (exitAt A X t θ w,N w)) else zeroP
  have ma := F.le t _ e.cut
  have mz : Measurable Z := Measurable.ite ma ((centerCad_meas x).comp (hf.comp
    (((e.exit_meas phy.exit).mono (F.le _) le_rfl).prodMk phy.input.meas))) measurable_const
  have he : ∀ᵐ w ∂P, ∀ v, centeredCut x A X t θ v w = (Z w).val v := by
    filter_upwards [(ae_restrict_iff' ma).mp (phy.edited e)] with w hw v
    by_cases ha : w ∈ A
    · rw [show Z w = centerCad x (f (exitAt A X t θ w,N w)) from by simp [Z,ha],
        centeredCut,indicator_of_mem ha]
      exact congrArg (centerState x) ((hw ha).2 v).symm
    · rw [show Z w = zeroP from by simp [Z,ha],centered_off ha]
  have hm : G23.JointLaw.path 0 (centeredCut x A X t θ) =ᵐ[P] Z :=
    he.mono fun _ hw => path_of_values hw
  constructor
  · intro B hb
    have h := mz hb
    rw [← symmDiff_symmDiff_cancel_left (Z ⁻¹' B)
      (G23.JointLaw.path 0 (centeredCut x A X t θ) ⁻¹' B)]
    exact h.symmDiff (F.le 0 _ (Filtration.IsComplete.measurableSet_of_null
      (measure_symmDiff_eq_zero_iff.mpr (hm.symm.preimage B)) 0))
  · filter_upwards [hm,he] with w hw he' v
    rw [hw,he']

theorem joint_data [F.IsComplete P] [IsProbabilityMeasure L] [IsProbabilityMeasure L']
    (phy : Physical P F t μ X N L f) (one : Edit P F t N A θ) (two : Edit P F t N A η)
    (h : Translates x L f L' g) (hf : Measurable f) (hg : Measurable g) :
    let Xc := centeredCut x A X t θ
    let Yc := centeredCut x A X t η
    let Z := record Xc Yc
    Measurable Z ∧ (∀ᵐ w ∂P, ∀ v, process Z v w = gap Xc Yc v w) ∧
      PairLaw P (post F t) Z A L' g (Xc 0) (Yc 0) := by
  intro Xc Yc Z
  obtain ⟨mx,hx⟩ := edited_read phy one hf x
  obtain ⟨my,hy⟩ := edited_read phy two hf x
  have mz : Measurable Z := mx.prodMk my
  have ma : MeasurableSet[post F t 0] A := by
    rw [show post F t 0 = F t from (Shift.const F t 0).trans (by rw [add_zero])]
    exact one.cut
  refine ⟨mz,?_,pairLaw_of_joint mz ma hg (center_exit_meas phy one x)
    (center_exit_meas phy two x) (centered_joint phy one two h hf hg)⟩
  filter_upwards [hx,hy] with w h₁ h₂ v
  simp only [Z,process,record,diff,Xc,Yc,h₁,h₂]
  rfl

omit [IsProbabilityMeasure P] in
theorem measured_starts {p' : Trial P F q H (k+1/2) K C (s J)}
    (hs : MeasuredStart p' X θ η k c) :
    let U := centeredCut p'.x p'.cut X p'.t θ
    let V := centeredCut p'.x p'.cut X p'.t η
    ∃ π₀ : Ω → Measure ℝ, Starts P (post F p'.t) U V p'.cut (V 0)
      (gapAt p'.cut X p'.t θ η 0) π₀ J c C k := by
  intro U V
  obtain ⟨π,hm,lo,_,hd,ho,hi⟩ := hs
  have h0 : post F p'.t 0 = F p'.t := (Shift.const F p'.t 0).trans (by rw [add_zero])
  refine ⟨fun w => move p'.x (π w),h0.symm ▸ p'.mc,?_,?_,?_,?_,?_⟩
  · intro B hb
    rw [h0,show V 0 = _ from cut_zero p'.x p'.cut X p'.t η]
    exact p'.mc.inter (((center_cont p'.x).measurable.comp lo) hb)
  · intro B hb
    rw [h0]
    exact p'.mc.inter (hd hb)
  · intro B hb
    rw [h0]
    exact p'.mc.inter (((move_meas p'.x).comp hm) hb)
  · exact ae_of_all _ fun w hw => ⟨(ho w hw).1,fun v =>
      ⟨centered_off hw θ v,centered_off hw η v⟩⟩
  filter_upwards [(ae_restrict_iff' (F.le _ _ p'.mc)).mp hi] with w hw ha
  obtain ⟨_,hl,hu,hπ,he,hf,hb⟩ := hw ha
  have h : Measurable (fun y : ℝ => y-p'.x) := measurable_id.sub measurable_const
  refine ⟨rfl,?_,?_,hl,hu,?_,?_⟩
  · dsimp only [U,V]
    rw [centered_initial,centered_initial]
    unfold exitState move
    unfold exitAt at he
    rw [he,Measure.map_add _ _ h,Measure.map_smul _ h.aemeasurable]
  · constructor
    rw [move,Measure.map_apply h MeasurableSet.univ,preimage_univ]
    exact hπ.measure_univ
  · simpa only [fourth,centered,move,sub_zero] using hf
  · intro l hle
    dsimp only [V]
    rw [centered_initial]
    exact hb l hle.1 hle.2

end DS5.Success.V8
#print axioms DS5.Success.V8.joint_data
#print axioms DS5.Success.V8.measured_starts
