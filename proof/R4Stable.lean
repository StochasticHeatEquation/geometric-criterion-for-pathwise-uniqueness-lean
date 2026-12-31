import R4Raw
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}

omit [F.IsRightContinuous] in
theorem gate_qmp (p : Gate.Prepared N ρ r μ w s hh x hc L T) :
    QuasiMeasurePreserving (Gate.oneWay L T ∘ fullArray N .all) P (P.map (fullArray N .all)) := by
  let Z := fullArray N .all
  have m : MeasurableSet {ω | Z ω ∈ L} := F.le _ _ ((Gate.mark_known N (s+h)) p.low_known)
  have d : Measurable (Gate.oneWay L T ∘ Z) :=
    Measurable.ite m (p.law.measurable.comp p.original.measurable) p.original.measurable
  rw [p.original.map_eq]
  refine ⟨d.aemeasurable,Measure.AbsolutelyContinuous.mk (fun B hB hzero => ?_)⟩
  rw [Measure.map_apply d hB]
  have z : P ((T ∘ Z) ⁻¹' B) = 0 := by
    rw [← Measure.map_apply (p.law.measurable.comp p.original.measurable) hB,
      (p.law.comp p.original).map_eq,hzero]
  have y : P (Z ⁻¹' B) = 0 := by
    rw [← Measure.map_apply p.original.measurable hB,p.original.map_eq,hzero]
  apply measure_mono_null _ (measure_union_null z y)
  intro ω hω
  change Gate.oneWay L T (Z ω) ∈ B at hω
  unfold Gate.oneWay at hω
  split at hω
  · exact Or.inl hω
  · exact Or.inr hω

theorem stable_spatial (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) (mw : Measurable[Gate.markPast N s] w) :
    let k := Physical.powerIndex α.val γ
    let Z := fullArray N .all
    let D := Gate.oneWay L T ∘ Z
    let z := fun e => r (μ,e)
    let A := {ω | 0 < w (Z ω)}
    let U := read s h k x (z ∘ Z)
    let V := read s h k x (z ∘ D)
    (∀ᵐ ω ∂P, ω ∈ A → Order s (z ∘ Z) (z ∘ D) ω) →
    SpatialData P (originalZoom F s hh) γ (Gate.relative N r μ s h k x w L T)
      (field A U V) (coeff A (zoomFixed b hh k x) γ U V) := by
  intro k Z D z A U V ho
  have sol := Strong.realize_marked N μ (b:=b) ha hr
  have hA : MeasurableSet[F s] A :=
    measurableSet_lt measurable_const (mw.comp (Gate.mark_known N s))
  have hd : Adapted F (Strong.track (z ∘ D)) := by
    intro t
    exact ((Gate.state_known N (b:=b) ha hr μ t).comp (Gate.upward_known N p t)).comp
      (Gate.mark_known N t)
  obtain ⟨M,_,hM⟩ := Theory15.marked_mild_after_cut
    (zoom_marked_path (D:=N) (b:=b) hh x sol) (s/h) (s/h+1)
  have hg := (div_pos zero_lt_one (zero_lt_one.trans ha.lower)).trans_le ha.power
  refine pair_raw b hg.le ha.sub.le hh hA p.original.measurable (gate_qmp N p)
    (z:=z) (hr.measurable.comp measurable_prodMk_left) sol.data.adapted hd sol.data.leftDensity ?_ ?_ ho
  · filter_upwards [hM] with ω hω
    exact hω.1.2.1.choose
  intro t ω
  let B := Gate.atState r μ (s+h*t)
  exact ⟨Gate.restricted w B (B ∘ Gate.oneWay L T) (Z ω),rfl,rfl⟩

end DotCM.Fields
#check @DotCM.Fields.gate_qmp
#print axioms DotCM.Fields.gate_qmp
#check @DotCM.Fields.stable_spatial
#print axioms DotCM.Fields.stable_spatial
