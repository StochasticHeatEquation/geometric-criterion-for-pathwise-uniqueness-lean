import Unified.Local17.WeakRealization
/- Source replay 24c8b2aa ScaledProbe, with Local17's focus and exponent. -/

/- Pull back Laplace probes by the spatial zoom. This is a calculation
on finite measures, including singular initial states. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Resolve
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace Unified.Local17.Rescale
open Physical (focus)

/- TrialRecovery.lean:36–85. -/
theorem affineVolume {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (volume : Measure ℝ).map (fun z => (z-x)/r) = ENNReal.ofReal r • volume := by
  let f := fun z : ℝ => z-x
  let g := fun z : ℝ => z*r⁻¹
  have eq : (fun z => (z-x)/r) = g ∘ f := by ext z; exact div_eq_mul_inv _ _
  rw [eq,← Measure.map_map (show Measurable g by unfold g; fun_prop)
    (show Measurable f by unfold f; fun_prop)]
  rw [show (volume : Measure ℝ).map f = volume from (measurePreserving_sub_right volume x).map_eq,
    Real.map_volume_mul_right (inv_ne_zero hr.ne'),inv_inv,abs_of_pos hr]

theorem affineMapDensityMeas {r : ℝ} (hr : 0 < r) (x : ℝ) {f : ℝ → ℝ≥0} (mf : Measurable f) :
    (Paths.densityMeasure f).map (fun z => (z-x)/r) =
      ENNReal.ofReal r • Paths.densityMeasure (fun z => f (z*r+x)) := by
  let g := fun z : ℝ => (z-x)/r
  have mg : Measurable g := by unfold g; fun_prop
  let H := fun z : ℝ => (f (z*r+x) : ℝ≥0∞)
  have mh : Measurable H := by unfold H; fun_prop
  have e : (Paths.densityMeasure f).map g = (volume.map g).withDensity H := by
    ext B hb
    rw [Measure.map_apply mg hb,Paths.densityMeasure,withDensity_apply _ (mg hb),
      withDensity_apply _ hb,← lintegral_indicator hb,lintegral_map (mh.indicator hb) mg,
      ← lintegral_indicator (mg hb)]
    apply lintegral_congr
    intro z
    by_cases h : g z ∈ B
    · rw [indicator_of_mem h, indicator_of_mem (show z ∈ g ⁻¹' B from h)]
      simp [H,g,div_mul_cancel₀ _ hr.ne']
    rw [indicator_of_notMem h, indicator_of_notMem (show z ∉ g ⁻¹' B from h)]
  exact e.trans (by rw [show (volume : Measure ℝ).map g = _ from affineVolume hr x,
    withDensity_smul_measure]; rfl)

theorem affineMapDensity {r : ℝ} (hr : 0 < r) (x : ℝ) {f : ℝ → ℝ≥0} (mf : Continuous f) :
    (Paths.densityMeasure f).map (fun z => (z-x)/r) =
      ENNReal.ofReal r • Paths.densityMeasure (fun z => f (z*r+x)) :=
  affineMapDensityMeas hr x mf.measurable

theorem regularFocus {ν : FiniteMeasure ℝ} (h : ν ∈ Shift.regularMeasures)
    {s : ℝ} (hs : 0 < s) (k x : ℝ) : focus s k x ν ∈ Shift.regularMeasures := by
  obtain ⟨f,mf,e⟩ := h
  let r := Real.sqrt s
  have hr : 0 < r := by unfold r; positivity
  let b := s^(-k-1/2)
  let c := ENNReal.ofReal b * ENNReal.ofReal r
  have hc : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  let g := fun z : ℝ => f (z*r+x)
  have mg : Continuous g := by unfold g; fun_prop
  refine ⟨fun z => c.toNNReal * g z,continuous_const.mul mg,?_⟩
  change ENNReal.ofReal b • (ν : Measure ℝ).map (fun z => (z-x)/r) = _
  rw [e,affineMapDensity hr x mf,smul_smul]
  have e' : (fun z => ((c.toNNReal * g z : ℝ≥0) : ℝ≥0∞)) =
      c • (fun z => (g z : ℝ≥0∞)) := by
    ext z
    simp only [ENNReal.coe_mul,ENNReal.coe_toNNReal hc,Pi.smul_apply,smul_eq_mul]
  unfold Paths.densityMeasure
  rw [e',withDensity_smul c mg.measurable.coe_nnreal_ennreal]

variable {s : ℝ}

noncomputable def rescaledProbe (hs : 0 < s) (c : ℝ) (hc : 0 ≤ c) (x : ℝ) (g : Probe) :
    Probe where
  f := .ofNormedAddCommGroup (fun y => c * g.f ((y-x)/Real.sqrt s))
    (by fun_prop) (c*‖g.f‖) fun y => by
      rw [norm_mul,Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (g.f.norm_coe_le_norm _) hc
  pos y := mul_nonneg hc (g.pos _)
  int := by
    have mi : Integrable g.f ((volume : Measure ℝ).map (fun y => (y-x)/Real.sqrt s)) := by
      rw [affineVolume (Real.sqrt_pos.mpr hs)]
      exact g.int.smul_measure ENNReal.ofReal_ne_top
    exact (mi.comp_measurable (show Measurable (fun y => (y-x)/Real.sqrt s) by fun_prop)).const_mul c

noncomputable def pull (hs : 0 < s) (k x : ℝ) (g : Probe) : Probe :=
  rescaledProbe hs (s^(-k-1/2)) (by positivity) x g

theorem testFocus (hs : 0 < s) (k x : ℝ) (g : Probe) (μ : State) :
    g.test (focus s k x μ) = (pull hs k x g).test μ := by
  unfold Probe.test Gaussian.pair
  congr 2
  change (∫ y, g.f y ∂ENNReal.ofReal (s^(-k-1/2)) •
    (μ : Measure ℝ).map (fun y => (y-x)/Real.sqrt s)) =
      ∫ y, s^(-k-1/2) * g.f ((y-x)/Real.sqrt s) ∂(μ : Measure ℝ)
  rw [integral_smul_measure,integral_map (by fun_prop) g.f.continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,integral_const_mul]

theorem resultFocus (hs : 0 < s) (k x : ℝ) (g : Probe) (P : Law) :
    g.result (P.map (focus s k x)) = (pull hs k x g).result P := by
  rw [Probe.result,integral_map (Physical.focus_meas _ _ _).aemeasurable g.measurable.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun μ => testFocus hs k x g μ)

theorem smoothFocus (hs : 0 < s) (k x : ℝ) (g : Probe) (w : ℝ) :
    pull hs k x (g.smooth w) = (pull hs k x g).smooth (Real.sqrt s*w) := by
  have e : (pull hs k x (g.smooth w)).f = ((pull hs k x g).smooth (Real.sqrt s*w)).f := by
    ext y
    change s^(-k-1/2) * (∫ z, g.f (Real.sqrt (w^2) * z + (y-x)/Real.sqrt s) ∂gaussianReal 0 1)
      = ∫ z, s^(-k-1/2) * g.f ((Real.sqrt ((Real.sqrt s*w)^2) * z + y - x)/Real.sqrt s)
        ∂gaussianReal 0 1
    rw [← integral_const_mul,mul_pow,Real.sq_sqrt hs.le,Real.sqrt_mul hs.le]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp only
    rw [show (Real.sqrt s * Real.sqrt (w^2) * z + y - x) / Real.sqrt s =
      Real.sqrt (w^2)*z + (y-x)/Real.sqrt s by field_simp; ring]
  exact (show ∀ a b : Probe, a.f = b.f → a = b from by
    rintro ⟨a,_,_⟩ ⟨b,_,_⟩ h
    cases h
    rfl) _ _ e

theorem zoomValue (hs : 0 < s) (k x : ℝ) {μ : State} (hμ : μ ∈ Shift.regularMeasures)
    (y : ℝ) :
    value (focus s k x μ) y = s^(-k) * value μ (y*Real.sqrt s+x) := by
  let c := ENNReal.ofReal (s^(-k-1/2)) * ENNReal.ofReal (Real.sqrt s)
  have hc : c ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  let f := Shift.recoveredProfile μ
  let g (z) := f (z*Real.sqrt s + x)
  have mg : Continuous g := by unfold g; fun_prop
  have h : (focus s k x μ : Measure ℝ) =
      Paths.densityMeasure (fun z => c.toNNReal*g z) := by
    change ENNReal.ofReal (s^(-k-1/2)) •
      (μ : Measure ℝ).map (fun z => (z-x)/Real.sqrt s) = _
    rw [Shift.recover_spec hμ,affineMapDensity (Real.sqrt_pos.mpr hs) x f.continuous,smul_smul]
    have e : (fun z => ((c.toNNReal * g z : ℝ≥0) : ℝ≥0∞)) = c • (fun z => (g z : ℝ≥0∞)) := by
      ext z
      simp only [ENNReal.coe_mul,ENNReal.coe_toNNReal hc,Pi.smul_apply,smul_eq_mul]
    unfold Paths.densityMeasure
    rw [e,withDensity_smul c mg.measurable.coe_nnreal_ennreal]
  have eq := Paths.density_unique (Shift.recoveredProfile (focus s k x μ)).continuous
    (continuous_const.mul mg) ((Shift.recover_spec (regularFocus hμ hs k x)).symm.trans h)
  unfold value
  rw [eq,Pi.mul_apply,NNReal.coe_mul]
  have ec : (c.toNNReal:ℝ) = s^(-k) := by
    change c.toReal = _
    unfold c
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity),Real.sqrt_eq_rpow,← Real.rpow_add hs,
      sub_add_cancel]
  rw [ec]

end Unified.Local17.Rescale

#check Unified.Local17.Rescale.affineVolume
#print axioms Unified.Local17.Rescale.affineVolume
#check Unified.Local17.Rescale.affineMapDensityMeas
#print axioms Unified.Local17.Rescale.affineMapDensityMeas
#check Unified.Local17.Rescale.affineMapDensity
#print axioms Unified.Local17.Rescale.affineMapDensity
#check Unified.Local17.Rescale.regularFocus
#print axioms Unified.Local17.Rescale.regularFocus
#check Unified.Local17.Rescale.rescaledProbe
#print axioms Unified.Local17.Rescale.rescaledProbe
#check Unified.Local17.Rescale.pull
#print axioms Unified.Local17.Rescale.pull
#check Unified.Local17.Rescale.testFocus
#print axioms Unified.Local17.Rescale.testFocus
#check Unified.Local17.Rescale.resultFocus
#print axioms Unified.Local17.Rescale.resultFocus
#check Unified.Local17.Rescale.smoothFocus
#print axioms Unified.Local17.Rescale.smoothFocus
#check Unified.Local17.Rescale.zoomValue
#print axioms Unified.Local17.Rescale.zoomValue
