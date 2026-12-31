import Unified.L15Boundary.InverseRead

/-! The two signs share the *same* killed path. At a negative sample z
the path is the positive one at η z. Both trials use W on the original
sample space. No equality of independently chosen versions is required. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open DotCM DotCM.Canon DotCM.Mix
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart Group06.Disjoint
open SHEUnified.Group19.Killed (Right FixedPull)
open scoped NNReal ENNReal ProbabilityTheory RealInnerProductSpace
namespace SHEUnified.PairFive.Separate.Absolute
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 760
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
    {θ η : Ω → Ω} {D : Set Ω} {q H a K A h k d p₀ : ℝ} {J : ℕ} {L₀ : ℝ≥0}
    {p : Trial P F q H a K A h} {δ : Ω → State} {X : Paths.Process Ω}
    {E : Type} [MeasurableSpace E] {N : ℝ≥0 → Ω → E}

/-- The deterministic edit has zero intersection with *every* shifted
future noise set, including when the old box ends exactly at the cut. -/
theorem canonical_read (W : WhiteNoise P F) {U : Type} [MeasurableSpace U]
    (μ : Measure U) [IsProbabilityMeasure μ] (B : NoiseSet) (l : ℝ≥0)
    (hb : 0 < volume.real B.carrier) (endTime : ∀ p ∈ B.carrier, p.1 ≤ (l:ℝ)) :
    InverseRead (Canon.driver W μ) l (T W μ (unitCell B)) (T W μ (-unitCell B)) := by
  have right := T_inverse W μ (-unitCell B)
  rw [neg_neg] at right
  refine ⟨measurable_T W μ _,measurable_T W μ _,qmp_T W μ _,T_inverse W μ _,right,
    past_T W μ _,past_T W μ _,?_,?_⟩
  · have hz : Measurable[Canon.history W μ l] (Canonical.readCell W μ B) :=
      (((Canon.driver W μ).past l B endTime).div_const _)
    refine ⟨tilt ∘ Canonical.readCell W μ B,tilt_meas.comp hz,
      fun z => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne',
      fun _ => ENNReal.ofReal_ne_top,Canonical.cell_image W μ B hb⟩
  intro A z
  have dis : (Shift.box l A).carrier ∩ B.carrier = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨a,ha,ea⟩ := hy.1
    have lo : (l:ℝ) < y.1 := by
      rw [← ea]
      exact lt_add_of_pos_right _ ha.2
    exact lo.not_ge (endTime _ hy.2)
  change DotCM.translate (-unitCell B) (input W μ z).1 (Shift.box l A) =
    (input W μ z).1 (Shift.box l A)
  rw [DotCM.translate,inner_neg_right,cell_overlap,dis,measureReal_empty,zero_div,neg_zero,add_zero]

/-- F t observability and the entry bound on the full unnormalised
increment. The killed initial condition restricts it only once. -/
theorem opening_data (e : Canonical.Early p D X N θ η δ k d p₀ L₀)
    (mδ : Measurable[F p.t] δ) (hh : 0 < h) (hA : 0 < A) :
    Measurable[F p.t] (D.indicator δ) ∧
    ∀ᵐ z ∂P, total (D.indicator δ z) ≤ A*h^a := by
  refine ⟨mδ.indicator e.swap.forward.cut,?_⟩
  filter_upwards [e.onCut] with z hx
  by_cases hz : z ∈ D
  · rw [indicator_of_mem hz]
    exact (hx hz).2.2.1
  rw [indicator_of_notMem hz]
  have eq : total 0 = 0 := by simp [total]
  rw [eq]
  positivity

variable (e : Canonical.Early p D X N θ η δ k d p₀ L₀)
    (i : InverseRead W p.t θ η)
    (z : Row W p D J (D.indicator δ) (gapAt D X p.t θ id))

include z in
theorem mass_off (r : ℝ≥0) :
    ∀ᵐ w ∂P, w ∉ D → z.trial.M r w = 0 := by
  refine ae_of_all _ fun w hw => ?_
  change gapAt D X p.t θ id (r-p.t) w = 0
  simp [gapAt,afterCut,hw]

theorem test_off (v : ℝ≥0) (hv : v ∈ Icc p.t 2) (r : ℝ≥0) (hr : r ∈ Icc p.t v) :
    ∀ᵐ w ∂P, w ∉ D → z.test v r w = 0 := by
  filter_upwards [z.trial.xn v hv,z.trial.bound v hv r hr,z.dominated (r:=r)
    ⟨hr.1,hr.2.trans hv.2⟩,mass_off z r] with w nn ub dom zero hw
  exact le_antisymm ((ub.trans dom).trans_eq (zero hw)) (nn r hr)

include e i z in
theorem negative_test (v : ℝ≥0) (hv : v ∈ Icc p.t 2) :
    Martingale (fun r : Icc p.t v => fun w => z.test v r.val (η w)) (interval F p.t v) P :=
  i.transport_mart e.swap (z.test_mart hv) (test_off z v hv)

/-- The grid weight stays at the current sample. It is not evaluated
a second time at the inverse point. -/
def negative (e : Canonical.Early p D X N θ η δ k d p₀ L₀)
    (i : InverseRead W p.t θ η)
    (z : Row W p D J (D.indicator δ) (gapAt D X p.t θ id)) :
    Trial P F q H a K A h where
  t := p.t
  x := p.x
  tx := p.tx
  J := z.origin.ball
  step := z.trial.step
  w := p.w
  wm := p.wm
  wb := p.wb
  cut := η ⁻¹' D
  mc := e.swap.image
  M := fun r w => z.trial.M r (η w)
  mart := i.transport_mart (Z:=z.trial.M) e.swap z.trial.mart (fun r _ => mass_off z r)
  mn := fun r hr => i.nonsingular.ae (z.trial.mn r hr)
  exitBound := i.nonsingular.ae z.trial.exitBound
  mass := fun r w => z.live r (η w)
  dom := fun r hr => i.nonsingular.ae (z.trial.dom r hr)
  X := fun v r w => z.test v r (η w)
  xm := fun v hv r hr => ((negative_test e i z v hv).stronglyMeasurable ⟨r,hr⟩).measurable
  xn := fun v hv => i.nonsingular.ae (z.trial.xn v hv)
  loc := fun v hv => interval_local (negative_test e i z v hv)
  endpoint := fun v hv => i.nonsingular.ae (z.trial.endpoint v hv)
  bound := fun v hv r hr => i.nonsingular.ae (z.trial.bound v hv r hr)

theorem negative_killed : (negative e i z).KilledAt PathR := by
  refine ⟨inferInstance,Wiener,inferInstance,coord,
    fun r w => z.origin.ν r (η w),z.origin.schedule,
    fun _ hr => ae_of_all _ (fun w => z.origin.support hr (η w)),?_,?_⟩
  · intro r hr
    filter_upwards [i.nonsingular.ae (z.version hr),i.nonsingular.ae (z.same_path hr)]
      with w hv hw
    rw [hw]
    exact hv
  intro v hv r hr
  filter_upwards [i.nonsingular.ae (z.paired hv hr),
    i.nonsingular.ae (z.same_path (r:=r) ⟨hr.1,hr.2.trans hv.2⟩)] with w h hw
  rw [hw]
  exact h

theorem both : Canonical.Stopped.{u,0} p D X θ η δ J z.trial (negative e i z) := by
  refine ⟨rfl,rfl,rfl,rfl,EventuallyEq.rfl,EventuallyEq.rfl,rfl,rfl,?_,
    ae_of_all _ (fun _ _ _ => rfl),z.right,i.nonsingular.ae z.right,?_,?_,
    ⟨PathR,negative_killed e i z⟩⟩
  · refine ae_of_all _ fun w v _ => ?_
    change gapAt D X p.t θ id (v+p.t-p.t) w = gapAt D X p.t θ id v w
    rw [add_tsub_cancel_right]
  · intro r _
    exact ae_of_all _ fun w => congrArg (z.live r) (i.left w)
  apply z.first
  filter_upwards [ae_restrict_mem (F.le _ _ z.cut)] with w hw
  exact indicator_of_mem hw _

include e i in
theorem both_walsh (C : ℝ) (hq : 2 < q) (hh : 0 < h) :
    ∃ r : Bool → Trial P F q H a K A h,
      Canonical.Stopped.{u,0} p D X θ η δ J (r true) (r false) ∧
      ∀ b, FarPair.OnWalsh ((r b).label C hq z.hk hh (null_test _)) W := by
  refine ⟨fun b => if b then z.trial else negative e i z,both e i z,?_⟩
  intro b
  cases b
  · apply stopped
    exact fun v hv => i.source (z.source v hv)
  exact z.walsh C hq hh

end SHEUnified.PairFive.Separate.Absolute
