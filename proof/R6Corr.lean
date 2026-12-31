import R6Shift
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv DotCM.Canon
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open SHEClosed.Actual.Limit (Plane)
variable {H : ℝ≥0 → Ω → ℝ → Conv.Space} {T : ℝ≥0} {ω : Ω}

def during (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → Conv.Space) (ω : Ω) (p : Plane) :=
  Tail.window 0 T H p.1.toNNReal ω p.2

def shiftVec (Q : NoiseSet) (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → Conv.Space) (ω : Ω) :=
  (Real.sqrt 2 / Real.sqrt (volume.real Q.carrier)) • ∫ z in Q.carrier, during T H ω z

omit m in
theorem during_eq (T : ℝ≥0) (H : ℝ≥0 → Ω → ℝ → Conv.Space) (ω : Ω) :
    during T H ω = (untilTime T).indicator (fun p => H p.1.toNNReal ω p.2) := by
  funext p
  simp [during,Tail.window,untilTime,indicator,Real.toNNReal_le_iff_le_coe]

theorem during_lp (p : Tail.Pred F H) (hc : Tail.clock 2 0 T H ω ≠ ∞) :
    MemLp (during T H ω) 2 volume := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.1 p.1.2 p.2) :=
    Measurable.mono p (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have ma : Measurable (fun z : Plane => H z.1.toNNReal ω z.2) :=
    hm.comp (show Measurable (fun z : Plane => ((z.1.toNNReal,ω),z.2)) by fun_prop)
  have mU : MeasurableSet (untilTime T) := measurable_fst measurableSet_Ioc
  rw [during_eq,memLp_indicator_iff_restrict mU.nullMeasurableSet]
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    ma.aestronglyMeasurable]
  have e : untilTime T = Ioc 0 (T:ℝ) ×ˢ (univ : Set ℝ) := by ext; simp [untilTime]
  have em : (volume : Measure Plane).restrict (untilTime T) =
      (volume.restrict (Ioc 0 (T:ℝ))).prod (volume : Measure ℝ) := by
    rw [e,Measure.volume_eq_prod,Measure.restrict_prod_eq_prod_univ]
  rw [em,lintegral_prod _]
  · simpa only [Tail.clock,NNReal.coe_zero,ENNReal.toReal_ofNat] using lt_top_iff_ne_top.mpr hc
  exact (ma.eNorm.pow_const _).aemeasurable

omit m in
theorem during_int (Q : NoiseSet) (h : MemLp (during T H ω) 2 volume) :
    IntegrableOn (during T H ω) Q.carrier volume := by
  let : IsFiniteMeasure (volume.restrict Q.carrier) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact lt_top_iff_ne_top.mpr Q.finiteVolume⟩
  exact (h.mono_measure Measure.restrict_le_self).integrable (by norm_num)

omit m in
theorem corr_inner (Q : NoiseSet) (h : MemLp (during T H ω) 2 volume) (y : Conv.Space) :
    corr Q T H ω y = ⟪y,shiftVec Q T H ω⟫_ℝ := by
  let K := fun z => ⟪y,during T H ω z⟫_ℝ
  have hm : MemLp K 2 volume := h.const_inner y
  have hi : IntegrableOn (fun z => K z * unitCell Q z) (untilTime T) volume :=
    (hm.integrable_mul (Lp.memLp (unitCell Q))).integrableOn
  have he : (untilTime T).indicator K = K := by
    funext z
    by_cases hz : z ∈ untilTime T
    · rw [indicator_of_mem hz]
    rw [indicator_of_notMem hz]
    change 0 = ⟪y,during T H ω z⟫_ℝ
    rw [during_eq,indicator_of_notMem hz,inner_zero_right]
  have e := cell_integral T Q K hi
  rw [he] at e
  rw [shiftVec,inner_smul_right,← integral_inner (during_int Q h)]
  exact e

end DotCM.Fields
#check @DotCM.Fields.during_eq
#print axioms DotCM.Fields.during_eq
#check @DotCM.Fields.during_lp
#print axioms DotCM.Fields.during_lp
#check @DotCM.Fields.during_int
#print axioms DotCM.Fields.during_int
#check @DotCM.Fields.corr_inner
#print axioms DotCM.Fields.corr_inner
