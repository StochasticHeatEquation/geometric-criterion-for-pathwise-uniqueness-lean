import Unified.Local17.ZoomJumpCost
import Unified.Local17.SpatialTest

/-! Time dilation commutes with the left limit strictly after time zero.
No continuity at jump times is used to identify the predictable density. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom.Jump
open Unified.Stable Filter Topology

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


open Physical (FM focus focus_meas)
variable {X : Paths.Process Ω} {u : Paths.Field Ω} {ν : FM} {α : ℝ}

theorem time_left (hT : 0 < T) (t : ℝ≥0) :
    Tendsto (fun s => T*s) (𝓝[<] t) (𝓝[<] (T*t)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_const.mul continuous_id).continuousAt.continuousWithinAt,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs using
    mul_lt_mul_of_pos_left (show s < t from hs) hT

theorem time_right (hT : 0 < T) (t : ℝ≥0) :
    Tendsto (fun s => T*s) (𝓝[>] t) (𝓝[>] (T*t)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_const.mul continuous_id).continuousAt.continuousWithinAt,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs using
    mul_lt_mul_of_pos_left (show t < s from hs) hT

omit m in
theorem cadlag (hT : 0 < T) (k x : ℝ) {w : Ω} (h : IsCadlag fun t => X t w) :
    IsCadlag fun t => process T k x X t w := by
  have hc := h.continuous_comp (focus_continuous T k x)
  exact ⟨fun t => (hc.isRightContinuous (T*t)).tendsto.comp (time_right hT t),
    fun t => ⟨_,(hc.tendsto_nhdsLT_leftLim (T*t)).comp (time_left hT t)⟩⟩

omit m in
theorem left (hT : 0 < T) (k x : ℝ) {w : Ω} (h : IsCadlag fun t => X t w)
    {t : ℝ≥0} (ht : 0 < t) :
    Function.leftLim (fun s => process T k x X s w) t =
      focus T k x (Function.leftLim (fun s => X s w) (T*t)) := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  exact tendsto_nhds_unique ((cadlag hT k x (X:=X) (w:=w) h).tendsto_nhdsLT_leftLim t)
    (((focus_continuous T k x).tendsto _).comp
      ((h.tendsto_nhdsLT_leftLim (T*t)).comp (time_left hT t)))

theorem left_density (hT : 0 < T) (k x : ℝ) (h : Paths.PathData P F α ν X u) :
    Paths.RepresentsLeft P (process T k x X) (field T k x u) := by
  have a := ((MeasurePreserving.id P).quasiMeasurePreserving.prodMap (time_ac hT)).ae
    h.leftDensity
  filter_upwards [a,Measure.quasiMeasurePreserving_fst.ae h.cadlag,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ))))]
    with p hp hc ht
  change FiniteMeasure.toMeasure (Function.leftLim (fun t => X t p.1) ((T:ℝ)*p.2).toNNReal) =
    Paths.densityMeasure (u ((T:ℝ)*p.2).toNNReal p.1) at hp
  rw [time_coe T (show 0 < p.2 from ht).le] at hp
  rw [left hT k x (X:=X) (w:=p.1) hc (Real.toNNReal_pos.mpr ht)]
  exact focus_density hT k x
    ((SHEClosed.Joint.predictable_measurable F h.predictable).comp
      (show Measurable (fun y : ℝ => ((T*p.2.toNNReal,p.1),y)) by fun_prop)) hp

theorem paths (hT : 0 < T) (k x : ℝ) (h : Paths.PathData P F α ν X u) :
    Paths.PathData P (changed F hT) α (focus T k x ν) (process T k x X) (field T k x u) := by
  refine ⟨fun t => (focus_meas _ _ _).comp (h.adapted (T*t)),?_,
    h.cadlag.mono fun w hw => cadlag hT k x (X:=X) (w:=w) hw,
    fun e => (h.gaussian e).mono fun w hw => transformed_continuous T k x hw,
    field_predictable hT k x h.predictable,left_density hT k x h,?_⟩
  · filter_upwards [h.initial] with w hw
    simp [process,hw]
  · intro t ht
    obtain ⟨g,mg,eq⟩ := h.fixed _ (mul_pos hT ht)
    refine ⟨fun w z => ((T:ℝ)^(-k)).toNNReal * g w (x+Real.sqrt T*z),
      fun z => measurable_const.mul (mg _),?_⟩
    filter_upwards [eq] with w hw
    exact ⟨continuous_const.mul (hw.1.comp (by fun_prop)),focus_density hT k x hw.1.measurable hw.2⟩

end Unified.Local17.Zoom.Jump

#check Unified.Local17.Zoom.Jump.time_left
#print axioms Unified.Local17.Zoom.Jump.time_left
#check Unified.Local17.Zoom.Jump.time_right
#print axioms Unified.Local17.Zoom.Jump.time_right
#check Unified.Local17.Zoom.Jump.cadlag
#print axioms Unified.Local17.Zoom.Jump.cadlag
#check Unified.Local17.Zoom.Jump.left
#print axioms Unified.Local17.Zoom.Jump.left
#check Unified.Local17.Zoom.Jump.left_density
#print axioms Unified.Local17.Zoom.Jump.left_density
#check Unified.Local17.Zoom.Jump.paths
#print axioms Unified.Local17.Zoom.Jump.paths
