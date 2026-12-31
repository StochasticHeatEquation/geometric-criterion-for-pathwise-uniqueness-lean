import Unified.Theory09.Power
import Unified.MildKernel

open MeasureTheory Filter Set SheTheorem TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {u : Paths.Field Ω} {X : Paths.Process Ω}
    {α : ℝ} {μ : FiniteMeasure ℝ} {a j : ℝ}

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

theorem anchor_left {Y : Clock.Trajectory} (hy : IsCadlag Y) (ha : 0 < a)
    {n : ℕ} {s : ℝ≥0} (hs : 0 < s) (hle : (s : WithTop ℝ≥0) ≤ floorStop Y a n) :
    1/(n:ℝ) ≤ anchor a (Y.leftLim s) := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
  apply ge_of_tendsto (((anchor_continuous ha).tendsto _).comp (hy.tendsto_nhdsLT_leftLim s))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact le_of_not_gt fun h => hle.not_gt ((floorStop_lt a n s).mpr ⟨r,hr,h⟩)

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


/-- Strict sublevels identify the common stop including a possible crossing at time zero.
The two clocks here are the original spacetime integrals. -/
theorem shapeStop_lt (hu : Paths.PredictableField F.predictable u) (hj : 0 ≤ j)
    (a : ℝ) (n : ℕ) (T t r : ℝ≥0) (ω : Ω) :
    shapeStop X u a j n T t ω < r ↔ t < r ∨ T < r ∨
      ∃ s : ℝ≥0, s < r ∧ ((n:ℝ) < (X s ω).mass ∨ anchor a (X s ω) < 1/(n:ℝ) ∨
        (n:ℝ≥0∞) < (∫⁻ p, Clock.power u j ω p ∂Clock.spaceTime s) ∨
        (n:ℝ≥0∞) < (∫⁻ p, Clock.power u 2 ω p ∂Clock.spaceTime s)) := by
  have hm : Clock.massStop (fun s => X s ω) T n < r ↔ T < r ∨
      ∃ s : ℝ≥0, s < r ∧ (n:ℝ) < (X s ω).mass := by
    rw [Clock.massStop, csInf_lt_iff (OrderBot.bddBelow _) ⟨T,Or.inl rfl⟩]
    constructor
    · rintro ⟨s, (rfl|h), hs⟩
      · exact Or.inl hs
      · exact Or.inr ⟨s,hs,h⟩
    · rintro (h|⟨s,hs,h⟩)
      · exact ⟨T,Or.inl rfl,h⟩
      · exact ⟨s,Or.inr h,hs⟩
  simp only [shapeStop,min_lt_iff,WithTop.coe_lt_coe,hm,floorStop_lt,energyStop_lt_iff,
    pathEnergy_power hu hj,pathEnergy_power hu (show (0:ℝ) ≤ 2 by norm_num),
    and_or_left,exists_or,or_assoc]

end Unified.Theory09
