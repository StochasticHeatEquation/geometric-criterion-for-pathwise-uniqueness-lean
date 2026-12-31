import Unified.Local20.WindowVariation
import Unified.Local20.SignedWitness

/-! Transport of the signed start, its Jordan parts, and its heat field.
The two measures may be singular and need not be ordered. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window

def diff (ν ξ : FiniteMeasure ℝ) :=
  (ν : Measure ℝ).toSignedMeasure - (ξ : Measure ℝ).toSignedMeasure

variable {h : ℝ} {A : Set ℝ}

theorem signed_eval (ν ξ : FiniteMeasure ℝ) (h k x : ℝ) (hA : MeasurableSet A) :
    zoomSigned ν ξ h k x A = h ^ (-k-1/2) *
      diff ν ξ ((fun z : ℝ => (z-x)/Real.sqrt h) ⁻¹' A) := by
  rw [zoomSigned,smul_apply,VectorMeasure.map_apply _ (by fun_prop) hA]
  rfl

theorem zoom_real (ν : Measure ℝ) (hh : 0 < h) (k x : ℝ) (hA : MeasurableSet A) :
    (zoomLaw ν h k x).real A = h ^ (-k-1/2) *
      ν.real ((fun z : ℝ => (z-x)/Real.sqrt h) ⁻¹' A) := by
  rw [measureReal_def,zoomLaw,smul_apply,Measure.map_apply (by fun_prop) hA,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem jordan_map (ν ξ : FiniteMeasure ℝ) (hh : 0 < h) (k x : ℝ) :
    (posStart (zoomSigned ν ξ h k x) : Measure ℝ) =
        zoomLaw (posStart (diff ν ξ)) h k x ∧
    (negStart (zoomSigned ν ξ h k x) : Measure ℝ) =
        zoomLaw (negStart (diff ν ξ)) h k x := by
  have hm : Measurable (fun z : ℝ => (z-x)/Real.sqrt h) := by fun_prop
  have hi (μ : FiniteMeasure ℝ) : IsFiniteMeasure (zoomLaw μ h k x) := by
    constructor
    rw [zoomLaw,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  constructor
  · apply Measure.ext
    intro E hE
    have := hi (posStart (diff ν ξ))
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (posStart (zoomSigned ν ξ h k x) : Measure ℝ).real E =
      (zoomLaw (posStart (diff ν ξ)) h k x).real E
    rw [(jordan_eval _ hE).1,zoomVariation _ _ hh,zoom_real _ hh _ _ hE,
      signed_eval _ _ _ _ _ hE,zoom_real _ hh _ _ hE,(jordan_eval _ (hm hE)).1]
    change (_ * (diff ν ξ).totalVariation.real _ + _) / 2 = _
    ring
  · apply Measure.ext
    intro E hE
    have := hi (negStart (diff ν ξ))
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (negStart (zoomSigned ν ξ h k x) : Measure ℝ).real E =
      (zoomLaw (negStart (diff ν ξ)) h k x).real E
    rw [(jordan_eval _ hE).2,zoomVariation _ _ hh,zoom_real _ hh _ _ hE,
      signed_eval _ _ _ _ _ hE,zoom_real _ hh _ _ hE,(jordan_eval _ (hm hE)).2]
    change (_ * (diff ν ξ).totalVariation.real _ - _) / 2 = _
    ring

theorem variation_le (ν ξ : FiniteMeasure ℝ) :
    (diff ν ξ).totalVariation.real univ ≤
      (ν : Measure ℝ).real univ + (ξ : Measure ℝ).real univ := by
  have h : (diff ν ξ).totalVariation ≤ (ν : Measure ℝ) + (ξ : Measure ℝ) := by
    rw [diff,SignedMeasure.totalVariation_eq_variation]
    exact VectorMeasure.variation_sub_le.trans
      (by rw [Measure.variation_toSignedMeasure,Measure.variation_toSignedMeasure])
  simpa only [measureReal_def,add_apply,ENNReal.toReal_add (measure_ne_top _ _)
    (measure_ne_top _ _)] using ENNReal.toReal_mono (measure_ne_top _ _) (h univ)

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → FiniteMeasure ℝ}

def startAt (X Y : Ω → FiniteMeasure ℝ) (h k x : ℝ) (ω : Ω) :=
  zoomSigned (X ω) (Y ω) h k x

omit m in
theorem start_meas (hX : Measurable[G] X) (hY : Measurable[G] Y) (hh : 0 < h) (k x : ℝ) :
    Measurable[G] (fun ω => (startAt X Y h k x ω).totalVariation) ∧
    ∀ E : Set ℝ, MeasurableSet E → Measurable[G] (fun ω => startAt X Y h k x ω E) := by
  let : MeasurableSpace Ω := G
  have hm : Measurable (fun z : ℝ => (z-x)/Real.sqrt h) := by fun_prop
  constructor
  · apply Measure.measurable_of_measurable_coe
    intro E hE
    simp only [startAt,zoomVariation _ _ hh,zoomLaw,smul_apply,smul_eq_mul,
      Measure.map_apply hm hE]
    exact measurable_const.mul ((Measure.measurable_coe (hm hE)).comp
      (variationMeas hX hY).subtypeVal)
  intro E hE
  simp only [startAt,signed_eval _ _ _ _ _ hE,diff,Measure.toSignedMeasure_sub_apply (hm hE)]
  exact measurable_const.mul
    ((((Measure.measurable_coe (hm hE)).comp hX.subtypeVal).ennreal_toReal).sub
      (((Measure.measurable_coe (hm hE)).comp hY.subtypeVal).ennreal_toReal))

theorem start_int (hg : G ≤ m) (hX : Measurable[G] X) (hY : Measurable[G] Y)
    (iX : Integrable (fun ω => (X ω : Measure ℝ).real univ) P)
    (iY : Integrable (fun ω => (Y ω : Measure ℝ).real univ) P)
    (hh : 0 < h) (k x : ℝ) :
    Integrable (fun ω => (startAt X Y h k x ω).totalVariation.real univ) P := by
  have hm := (start_meas hX hY hh k x).1.mono hg le_rfl
  refine ((iX.add iY).const_mul (h ^ (-k-1/2))).mono'
    ((Measure.measurable_coe MeasurableSet.univ).comp hm).ennreal_toReal.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg measureReal_nonneg,startAt,zoomVariation _ _ hh,
    zoom_real _ hh _ _ MeasurableSet.univ,preimage_univ]
  exact mul_le_mul_of_nonneg_left (variation_le _ _) (by positivity)

omit m in
theorem heat_eq (X Y : Ω → FiniteMeasure ℝ) (hh : 0 < h) (k x : ℝ) (ω : Ω) (p : ℝ × ℝ) :
    variationHeat (startAt X Y h k x) ω p =
      h ^ (-k) * HeatStart.evolve (variationState (X ω) (Y ω)) (h*p.1) (x+Real.sqrt h*p.2) := by
  rw [variationHeat,startAt,zoomVariation _ _ hh]
  by_cases hp : 0 < p.1
  · exact heatZoom _ hh hp _ _ _
  · have hn := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hh.le (not_lt.mp hp))
    simp [HeatStart.evolve,heatKernel,hp,hn]

end Unified.Local20.Window

#check Unified.Local20.Window.start_meas
#print axioms Unified.Local20.Window.jordan_map
#print axioms Unified.Local20.Window.start_int
#print axioms Unified.Local20.Window.heat_eq
