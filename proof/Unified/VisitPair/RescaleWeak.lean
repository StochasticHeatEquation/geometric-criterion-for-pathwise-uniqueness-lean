import Unified.VisitPair.RescaleCoefficient

/- Only the WeakData clauses of the original regularized solution are used.
This applies also to paths with zero initial measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair.Dilation
open Local17.Zoom
open Local17.Physical (focus focus_meas)

variable {Ω : Type*} [ms : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 ms} {T : ℝ≥0} {α : ℝ}
  {μ : State} {X : Paths.Process Ω} {v : Paths.Field Ω}

theorem weak_left (hT : 0 < T) (k x : ℝ) (p : Paths.WeakData P F α μ X v) :
    Paths.RepresentsLeft P (process T k x X) (field T k x v) := by
  have e := ((MeasurePreserving.id P).quasiMeasurePreserving.prodMap (time_ac hT)).ae
    p.leftDensity
  filter_upwards [e,Measure.quasiMeasurePreserving_fst.ae p.cadlag,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ))))]
    with q hq hc ht
  change FiniteMeasure.toMeasure (Function.leftLim (fun t => X t q.1) ((T:ℝ)*q.2).toNNReal) =
    Paths.densityMeasure (v ((T:ℝ)*q.2).toNNReal q.1) at hq
  rw [time_coe T (show 0 < q.2 from ht).le] at hq
  rw [Jump.left hT k x (X:=X) (w:=q.1) hc (Real.toNNReal_pos.mpr ht)]
  exact focus_density hT k x
    ((SHEClosed.Joint.predictable_measurable F p.predictable).comp
      (show Measurable (fun z : ℝ => ((T*q.2.toNNReal,q.1),z)) by fun_prop)) hq

theorem weak_data (hT : 0 < T) (k x : ℝ) (p : Paths.WeakData P F α μ X v) :
    Paths.WeakData P (changed F hT) α (focus T k x μ) (process T k x X) (field T k x v) := by
  refine ⟨fun t => (focus_meas _ _ _).comp (p.adapted (T*t)),?_,
    p.cadlag.mono fun ω h => Jump.cadlag hT k x (X:=X) (w:=ω) h,
    fun e => (p.gaussian e).mono fun ω h => transformed_continuous T k x h,
    field_predictable hT k x p.predictable,weak_left hT k x p⟩
  filter_upwards [p.initial] with ω hw
  simp [process,hw]

end Unified.VisitPair.Dilation
