import STV8CutData

/-! Identify the original deterministic schedule at a cut with the
Brownian survival test, including the initial restriction and endpoint. -/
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

variable {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ} {a : ℝ} {p' : Trial P F q H a K C (s J)}

/-- The intervals as given in the original success-transfer statement. -/
def DyadicSchedule (p' : Trial P F q H a K C (s J)) :=
  ∀ i ∈ Finset.Icc 1 J, ∀ r ∈ stage J i ((2-p'.t : ℝ≥0) : ℝ),
    p'.J (r+p'.t) = {y | |y-p'.x| < K * (s i)^(1/q)}

omit [IsProbabilityMeasure Q] in
theorem translated_survival (hJ : 1 ≤ J) (hj : s J ≤ 1/4)
    (h : DyadicSchedule p') (W : ℝ≥0 → Ξ → ℝ) (Q : Measure Ξ) (y : ℝ) :
    FarPair.survival Q W p'.J p'.t 2 y =
      survival W Q J ((2-p'.t : ℝ≥0) : ℝ) K q (y-p'.x) := by
  have ht : ((2-p'.t : ℝ≥0) : ℝ) ≤ 1-s J := by
    rw [NNReal.coe_sub p'.time,NNReal.coe_ofNat]
    linarith [p'.duration.2]
  unfold FarPair.survival survival
  congr 1
  ext z
  simp only [mem_ofPred_eq,mem_compl_iff,Unified.Theory07.Killing.failure,mem_iUnion,
    hits,pathAbs,Unified.Theory07.Killing.radius]
  constructor
  · rintro hw ⟨i,hi,r,hr,hbad⟩
    have hle : r ≤ 2-p'.t := NNReal.coe_le_coe.mp hr.2.1
    have hh := hw (r+p'.t) (in_cut p' hle)
    rw [h i hi r hr,add_tsub_cancel_right] at hh
    change |y + W r z - p'.x| < K*(s i)^(1/q) at hh
    rw [show y + W r z - p'.x = y-p'.x + W r z by ring] at hh
    exact hh.not_ge hbad
  · intro he r hr
    have hm : r-p'.t ∈ ⋃ i ∈ Finset.Icc 1 J, stage J i ((2-p'.t : ℝ≥0) : ℝ) := by
      rw [stage_cover hJ ht]
      exact NNReal.coe_le_coe.mpr (tsub_le_tsub_right hr.2 p'.t)
    obtain ⟨i,hi,hs⟩ := mem_iUnion₂.mp hm
    have heq := h i hi (r-p'.t) hs
    rw [tsub_add_cancel_of_le hr.1] at heq
    rw [heq]
    change |y + W (r-p'.t) z - p'.x| < K*(s i)^(1/q)
    rw [show y + W (r-p'.t) z - p'.x = y-p'.x + W (r-p'.t) z by ring]
    exact lt_of_not_ge (fun hb => he ⟨i,hi,r-p'.t,hs,hb⟩)

omit [IsProbabilityMeasure Q] in
theorem survival_restricted (hJ : 1 ≤ J) (hj : s J ≤ 1/4)
    (h : DyadicSchedule p') (sched : FarPair.Schedule Ξ Q W p'.t p'.x p'.J)
    (δ : State) :
    (∫ y, FarPair.survival Q W p'.J p'.t 2 y ∂δ.toMeasure.restrict (p'.J p'.t)) =
    ∫ y, survival W Q J ((2-p'.t : ℝ≥0) : ℝ) K q y ∂move p'.x δ.toMeasure := by
  let G := FarPair.survival Q W p'.J p'.t 2
  have hm : Measurable G := sched.borel 2 ⟨p'.time,le_rfl⟩ p'.t ⟨le_rfl,p'.time⟩
  have he := translated_survival hJ hj h W Q
  have hfun : survival W Q J ((2-p'.t : ℝ≥0) : ℝ) K q = fun z => G (z+p'.x) := by
    funext z
    simpa only [G,add_sub_cancel_right] using (he (z+p'.x)).symm
  have ms : Measurable (survival W Q J ((2-p'.t : ℝ≥0) : ℝ) K q) := by
    rw [hfun]
    exact hm.comp (measurable_id.add measurable_const)
  have hA : MeasurableSet (p'.J p'.t) := by
    obtain ⟨r,_,er⟩ := sched.balls p'.t ⟨le_rfl,p'.time⟩
    rw [er]
    exact measurableSet_lt (show Measurable (fun y : ℝ => |y-p'.x|) by fun_prop) measurable_const
  have zero : ∀ y ∉ p'.J p'.t, G y = 0 := by
    intro y hy
    have hnull : Q {z | ∀ r ∈ Icc p'.t 2, y + W (r-p'.t) z ∈ p'.J r} = 0 := by
      apply measure_mono_null (t:={z | W 0 z ≠ 0}) _ (ae_iff.mp sched.brownian.eval_zero_ae_eq_zero)
      intro z hz hzero
      have hz' := hz p'.t ⟨le_rfl,p'.time⟩
      simp [hzero,hy] at hz'
    exact congrArg ENNReal.toReal hnull |>.trans ENNReal.toReal_zero
  rw [move,integral_map (show Measurable (fun y : ℝ => y-p'.x) from
    measurable_id.sub measurable_const).aemeasurable ms.aestronglyMeasurable,
    ← integral_indicator hA]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← he y]
  by_cases hy : y ∈ p'.J p'.t
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    exact (zero y hy).symm

end DS5.Success.V8
#print axioms DS5.Success.V8.survival_restricted
