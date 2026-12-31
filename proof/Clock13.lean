import Gate13
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

theorem actual_meas (hu : Unified.Paths.PredictableField F.predictable u) :
    Measurable (Function.uncurry (field u)) :=
  (measurable_leftField hu).comp
    ((measurable_fst.snd.prodMk measurable_fst.fst).prodMk measurable_snd)

def tally (u : Unified.Paths.Field Ω) (j : ℝ) (E : Set Ω) (o : Ω) (t : ℝ) :=
  E.indicator (fun w => ∫ s in Ioc 0 t, powerRate (field u) j s w) o

theorem tally_meas (hu : Unified.Paths.PredictableField F.predictable u)
    {E : Set Ω} (he : MeasurableSet E) (j t : ℝ) :
    Measurable (fun o => tally u j E o t) := by
  have g : Measurable (Function.uncurry (powerRate (field u) j)) :=
    (((actual_meas hu).pow (measurable_const (a := j))).stronglyMeasurable.integral_prod_right'
      (ν := volume)).measurable
  exact ((g.stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioc 0 t))).measurable).indicator he

theorem tally_right {E : Set Ω} {o : Ω}
    (ene : o ∈ E → Integrable (en u j o) (Unified.Clock.spaceTime T))
    (t : ℝ) (ht : t ∈ Ico 0 (T:ℝ)) :
    ContinuousWithinAt (tally u j E o) (Ici t) t := by
  by_cases ho : o ∈ E
  · have hi : Integrable (fun s => powerRate (field u) j s o) (clockVol T) :=
      (ene ho).integral_prod_left
    have i : IntervalIntegrable (fun s => powerRate (field u) j s o) volume 0 (T:ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le T.2).mpr hi
    have cc := intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
    rw [uIcc_of_le (show (0:ℝ) ≤ (T:ℝ) from T.2)] at cc
    have c : ContinuousOn (tally u j E o) (Icc 0 (T:ℝ)) := by
      apply cc.congr
      intro s hs
      rw [tally, indicator_of_mem ho]
      exact (intervalIntegral.integral_of_le hs.1).symm
    apply (c t ⟨ht.1,ht.2.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)] with s hs hs'
    exact ⟨ht.1.trans hs,le_of_lt hs'⟩
  · have e : tally u j E o = fun _ => 0 := funext fun _ => indicator_of_notMem ho _
    rw [e]
    exact continuousWithinAt_const

theorem right_real {A : Type} [TopologicalSpace A] {Y : ℝ≥0 → A}
    (c : IsCadlag Y) (t : ℝ) :
    ContinuousWithinAt (fun s : ℝ => Y s.toNNReal) (Ici t) t := by
  exact (continuousWithinAt_Ioi_iff_Ici.mp (c.isRightContinuous t.toNNReal)).comp
    (f := Real.toNNReal) (by fun_prop) (fun s hs => Real.toNNReal_mono hs)
