import Unified.ClockStop
import SheTheorem.EnergyLocalization
import Mathlib.MeasureTheory.Integral.Prod
import Unified.MildKernel

/-! Isolated source reuse from Theory09 at 32eb522bf. Only the
energy/clock identification from Power and the stopping interface
are needed. Replacing this import by Unified.Theory09.Stopping and
opening Unified.Theory09 gives the joint version. -/
open MeasureTheory Filter Set SheTheorem TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local18.Cuts

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {u : Paths.Field Ω} {X : Paths.Process Ω}
    {α : ℝ} {μ : FiniteMeasure ℝ} {a j : ℝ}

def rootRate (u : Paths.Field Ω) (j : ℝ) (t : ℝ≥0) (ω : Ω) (y : ℝ) : ℝ :=
  (u t ω y : ℝ) ^ (j/2)

theorem pred_rootRate (hu : Paths.PredictableField F.predictable u) (j : ℝ) :
    PredictableField F (rootRate u j) :=
  (NNReal.continuous_coe.measurable.comp hu).pow_const _

theorem pathEnergy_power (hu : Paths.PredictableField F.predictable u) (hj : 0 ≤ j)
    (t : ℝ≥0) (ω : Ω) :
    pathEnergy (rootRate u j) t ω =
      ∫⁻ p, Clock.power u j ω p ∂Clock.spaceTime t := by
  rw [Clock.spaceTime,lintegral_prod _ (Clock.measurable_power hu _ ω).aemeasurable]
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro y
  simp only [rootRate, Clock.power, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) j),
    ← Real.rpow_two, ← Real.rpow_mul (NNReal.coe_nonneg _), div_mul_cancel₀ j (two_ne_zero),
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hj, ENNReal.ofReal_coe_nnreal]

def anchor (a : ℝ) (ν : FiniteMeasure ℝ) : ℝ :=
  ∫ y, heatKernel (a/2) y ∂(ν : Measure ℝ)

theorem anchor_continuous (ha : 0 < a) : Continuous (anchor a) := by
  have ht : 0 < a/2 := by positivity
  let f := BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_heatKernel ht)
    (heatKernel (a/2) 0) (fun y => by
      rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
      exact heatKernel_le_at_zero ht _)
  exact FiniteMeasure.continuous_integral f

theorem anchor_measurable (ha : 0 < a) : Measurable (anchor a) := by
  have h := (continuous_heatKernel (show 0 < a/2 by positivity)).measurable
  have hm : Measurable (fun ν : FiniteMeasure ℝ => (ν : Measure ℝ)) := measurable_subtypeVal
  convert ((Measure.measurable_lintegral h.ennreal_ofReal).comp hm).ennreal_toReal using 1
  funext ν
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => heatKernel_nonneg _ _)
    h.aestronglyMeasurable

def floorStop (Y : Clock.Trajectory) (a : ℝ) (n : ℕ) : WithTop ℝ≥0 :=
  sInf {r | ∃ s : ℝ≥0, (s : WithTop ℝ≥0) = r ∧ anchor a (Y s) < 1/(n:ℝ)}

theorem floorStop_lt {Y : Clock.Trajectory} (a : ℝ) (n : ℕ) (t : ℝ≥0) :
    floorStop Y a n < t ↔ ∃ s : ℝ≥0, s < t ∧ anchor a (Y s) < 1/(n:ℝ) := by
  rw [floorStop,sInf_lt_iff]
  exact ⟨fun ⟨_,⟨s,rfl,h⟩,hs⟩ => ⟨s,WithTop.coe_lt_coe.mp hs,h⟩,
    fun ⟨s,hs,h⟩ => ⟨s,⟨s,rfl,h⟩,WithTop.coe_lt_coe.mpr hs⟩⟩

theorem floorStop_time [F.IsRightContinuous] [F.IsComplete P]
    (h : Paths.PathData P F α μ X u) (ha : 0 < a) (n : ℕ) :
    IsStoppingTime F (fun ω => floorStop (fun s => X s ω) a n) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let q := denseSeq ℝ≥0
  have hm : MeasurableSet[F t] (⋃ i : ℕ, ⋃ (_ : q i < t),
      {ω | anchor a (X (q i) ω) < 1/(n:ℝ)}) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
      F.mono hi.le _ (measurableSet_lt ((anchor_measurable ha).comp (h.adapted _))
        measurable_const)
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) hm
  filter_upwards [h.cadlag] with ω hω
  simp only [mem_ofPred_eq,mem_iUnion,floorStop_lt]
  constructor
  · rintro ⟨s,hs,hb⟩
    have hg := ((((anchor_continuous ha).tendsto _).comp
      (hω.isRightContinuous s)).eventually (gt_mem_nhds hb))
    obtain ⟨v,hv,hg'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
    obtain ⟨i,hi⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (lt_min (show s < v from hv) hs))
    exact ⟨i,(lt_min_iff.mp hi.2).2,hg' ⟨hi.1,(lt_min_iff.mp hi.2).1⟩⟩
  · rintro ⟨i,hi,hb⟩
    exact ⟨q i,hi,hb⟩

/-- t ∧ τₙ. Both energy stops use exactly the same field as the left density. -/
def shapeStop (X : Paths.Process Ω) (u : Paths.Field Ω) (a j : ℝ) (n : ℕ)
    (T t : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  min t (min (Clock.massStop (fun s => X s ω) T n : WithTop ℝ≥0)
    (min (floorStop (fun s => X s ω) a n)
      (min (energyStop (rootRate u j) n ω) (energyStop (rootRate u 2) n ω))))

theorem shapeStop_time [F.IsRightContinuous] [F.IsComplete P]
    (h : Paths.PathData P F α μ X u) (ha : 0 < a) (j : ℝ) (n : ℕ) (T t : ℝ≥0) :
    IsStoppingTime F (shapeStop X u a j n T t) :=
  (isStoppingTime_const _ _).min ((Clock.massStop_isStoppingTime h.adapted h.cadlag T n).min
    ((floorStop_time h ha n).min (((pred_rootRate h.predictable j).isStoppingTime_energyStop n).min
      ((pred_rootRate h.predictable 2).isStoppingTime_energyStop n))))


end Unified.Local18.Cuts
