import CMHeatGrid
import Unified.Local17.ZoomJumpPaths

/-! Dilation only needs the product measure left density;
no fixed-time modification of the regularized scheme is assumed. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
open Unified.Local16 ShortV8 ClockRoot Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ q k x d : ℝ} {s δ : ℝ≥0}

open Unified.Local17 Zoom
open Physical (focus powerIndex FM)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
variable {T : ℝ≥0} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω}

omit [IsProbabilityMeasure P] in
theorem zoom_weak (hT : 0 < T) (k x : ℝ) (h : Paths.WeakData P F α μ X u) :
    Paths.WeakData P (changed F hT) α (focus T k x μ) (process T k x X) (field T k x u) := by
  refine ⟨fun t => (Physical.focus_meas _ _ _).comp (h.adapted (T*t)),?_,
    h.cadlag.mono fun w hw => Jump.cadlag hT k x (X:=X) (w:=w) hw,
    fun e => (h.gaussian e).mono fun w hw => transformed_continuous T k x hw,
    field_predictable hT k x h.predictable,?_⟩
  · filter_upwards [h.initial] with w hw
    simp [process,hw]
  · have a := ((MeasurePreserving.id P).quasiMeasurePreserving.prodMap (time_ac hT)).ae
      h.leftDensity
    filter_upwards [a,Measure.quasiMeasurePreserving_fst.ae h.cadlag,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ))))]
      with p hp hc ht
    change FiniteMeasure.toMeasure (Function.leftLim (fun t => X t p.1) ((T:ℝ)*p.2).toNNReal) =
      Paths.densityMeasure (u ((T:ℝ)*p.2).toNNReal p.1) at hp
    rw [time_coe T (show 0 < p.2 from ht).le] at hp
    rw [Jump.left hT k x (X:=X) (w:=p.1) hc (Real.toNNReal_pos.mpr ht)]
    exact focus_density hT k x
      ((SHEClosed.Joint.predictable_measurable F h.predictable).comp
        (show Measurable (fun y : ℝ => ((T*p.2.toNNReal,p.1),y)) by fun_prop)) hp

end DotCM.Mix
#check @DotCM.Mix.zoom_weak
#print axioms DotCM.Mix.zoom_weak
