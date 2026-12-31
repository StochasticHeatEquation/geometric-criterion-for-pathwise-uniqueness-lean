import Unified.Local17.HeatChange

/-! Transform the Gaussian path data, including the predictable left
density on product measure and the fixed-time continuous densities. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}

open Physical (FM focus focus_meas)
open Filter

def process (T : ℝ≥0) (k x : ℝ) (X : Paths.Process Ω) : Paths.Process Ω :=
  fun t w => focus T k x (X (T*t) w)

theorem focus_continuous (T : ℝ≥0) (k x : ℝ) : Continuous (focus T k x) := by
  let f := fun z : ℝ => (z-x)/Real.sqrt T
  let c := (T:ℝ)^(-k-1/2)
  have e : focus T k x = fun μ : FM => c.toNNReal • μ.map f := by
    ext μ : 1
    apply Subtype.ext
    rfl
  rw [e]
  exact (continuous_const (y:=c.toNNReal)).smul (FiniteMeasure.continuous_map (f:=f) (by unfold f; fun_prop))

theorem focus_density (hT : 0 < T) (k x : ℝ) {μ : FM} {f : ℝ → ℝ≥0}
    (mf : Measurable f) (e : (μ : Measure ℝ) = Paths.densityMeasure f) :
    (focus T k x μ : Measure ℝ) = Paths.densityMeasure
      (fun z => ((T:ℝ)^(-k)).toNNReal * f (x+Real.sqrt T*z)) := by
  have ht := NNReal.coe_pos.mpr hT
  have hs := Real.sqrt_pos.mpr ht
  change ENNReal.ofReal ((T:ℝ)^(-k-1/2)) •
    (μ : Measure ℝ).map (fun z => (z-x)/Real.sqrt T) = _
  rw [e,Rescale.affineMapDensityMeas hs x mf,smul_smul,
    ← ENNReal.ofReal_mul (by positivity)]
  have fac : (T:ℝ)^(-k-1/2) * Real.sqrt T = (T:ℝ)^(-k) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add ht,sub_add_cancel]
  let g := fun z : ℝ => f (z*Real.sqrt T+x)
  have mg : Measurable g := by unfold g; fun_prop
  have eq : (fun z : ℝ => ((((T:ℝ)^(-k)).toNNReal * f (x+Real.sqrt T*z) : ℝ≥0) : ℝ≥0∞)) =
      ENNReal.ofReal ((T:ℝ)^(-k)) • (fun z => (g z : ℝ≥0∞)) := by
    funext z
    rw [ENNReal.coe_mul,
      Pi.smul_apply,smul_eq_mul,add_comm x,mul_comm (Real.sqrt T)]
    rfl
  unfold Paths.densityMeasure
  rw [fac,eq,withDensity_smul _ mg.coe_nnreal_ennreal]

theorem time_ac (hT : 0 < T) :
    QuasiMeasurePreserving (fun t : ℝ => (T:ℝ)*t)
      (volume.restrict (Ioi 0)) (volume.restrict (Ioi 0)) := by
  have ht := NNReal.coe_pos.mpr hT
  have h : QuasiMeasurePreserving (fun t : ℝ => (T:ℝ)*t) volume volume := by
    refine ⟨by fun_prop,?_⟩
    rw [Real.map_volume_mul_left ht.ne']
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  exact h.restrict (fun _ e => mul_pos ht e)

theorem time_coe (T : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    ((T:ℝ)*t).toNNReal = T*t.toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg _) ht),NNReal.coe_mul,
    Real.coe_toNNReal _ ht]

variable {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

omit m in
theorem transformed_continuous (T : ℝ≥0) (k x : ℝ) {w : Ω}
    (h : Continuous fun t => X t w) : Continuous fun t => process T k x X t w :=
  (focus_continuous T k x).comp (h.comp (continuous_const.mul continuous_id))

theorem transformed_left (hT : 0 < T) (k x : ℝ) (h : Paths.PathData P F 2 μ X u) :
    Paths.RepresentsLeft P (process T k x X) (field T k x u) := by
  have a := ((MeasurePreserving.id P).quasiMeasurePreserving.prodMap (time_ac hT)).ae
    h.leftDensity
  filter_upwards [a,Measure.quasiMeasurePreserving_fst.ae (h.gaussian rfl),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ))))]
    with p hp hc ht
  change FiniteMeasure.toMeasure (Function.leftLim (fun t => X t p.1) ((T:ℝ)*p.2).toNNReal) =
    Paths.densityMeasure (u ((T:ℝ)*p.2).toNNReal p.1) at hp
  rw [time_coe T (show 0 < p.2 from ht).le,hc.continuousWithinAt.leftLim_eq] at hp
  rw [(transformed_continuous T k x hc).continuousWithinAt.leftLim_eq]
  exact focus_density hT k x
    ((SHEClosed.Joint.predictable_measurable F h.predictable).comp
      (show Measurable (fun y : ℝ => ((T*p.2.toNNReal,p.1),y)) by fun_prop)) hp

theorem transformed_paths (hT : 0 < T) (k x : ℝ) (h : Paths.PathData P F 2 μ X u) :
    Paths.PathData P (changed F hT) 2 (focus T k x μ) (process T k x X) (field T k x u) := by
  have cc := (h.gaussian rfl).mono fun w hw => transformed_continuous T k x hw
  refine ⟨fun t => (focus_meas _ _ _).comp (h.adapted (T*t)),?_,
    cc.mono fun _ hw => hw.isCadlag,fun _ => cc,field_predictable hT k x h.predictable,
    transformed_left hT k x h,?_⟩
  · filter_upwards [h.initial] with w hw
    simp [process,hw]
  · intro t ht
    obtain ⟨g,mg,eq⟩ := h.fixed _ (mul_pos hT ht)
    refine ⟨fun w z => ((T:ℝ)^(-k)).toNNReal * g w (x+Real.sqrt T*z),
      fun z => measurable_const.mul (mg _),?_⟩
    filter_upwards [eq] with w hw
    exact ⟨continuous_const.mul (hw.1.comp (by fun_prop)),focus_density hT k x hw.1.measurable hw.2⟩

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.process
#print axioms Unified.Local17.Zoom.process
#check Unified.Local17.Zoom.focus_continuous
#print axioms Unified.Local17.Zoom.focus_continuous
#check Unified.Local17.Zoom.focus_density
#print axioms Unified.Local17.Zoom.focus_density
#check Unified.Local17.Zoom.time_ac
#print axioms Unified.Local17.Zoom.time_ac
#check Unified.Local17.Zoom.time_coe
#print axioms Unified.Local17.Zoom.time_coe
#check Unified.Local17.Zoom.transformed_continuous
#print axioms Unified.Local17.Zoom.transformed_continuous
#check Unified.Local17.Zoom.transformed_left
#print axioms Unified.Local17.Zoom.transformed_left
#check Unified.Local17.Zoom.transformed_paths
#print axioms Unified.Local17.Zoom.transformed_paths
