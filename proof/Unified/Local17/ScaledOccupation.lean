import Unified.Local17.ScaledProbe
/- Source replay 24c8b2aa ScaledOccupation, with Local17's focus and exponent. -/

/- Rescale a discounted occupation measure by the inverse time factor.
Spatial quasi-invariance transports the almost-everywhere envelope. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Resolve
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace Unified.Local17.Rescale
open Physical (focus)

variable {s r k a j q C : ℝ} {P : Law}

noncomputable def rescaledLaw (s k x : ℝ) (P : Law) : Law :=
  ENNReal.ofReal s⁻¹ • P.map (focus s k x)

theorem rescaledFinite [IsFiniteMeasure P] (s k x : ℝ) :
    IsFiniteMeasure (rescaledLaw s k x P) := by
  refine ⟨?_⟩
  rw [rescaledLaw,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem reverseVolume (hr : 0 < r) (x : ℝ) :
    (volume : Measure ℝ).map (fun y => y*r+x) = ENNReal.ofReal r⁻¹ • volume := by
  have mm : Measurable (fun y : ℝ => y*r) := by fun_prop
  have ma : Measurable (fun y : ℝ => y+x) := by fun_prop
  rw [show (fun y => y*r+x) = (fun y : ℝ => y+x) ∘ (fun y => y*r) from rfl,
    ← Measure.map_map ma mm,Real.map_volume_mul_right hr.ne',abs_of_pos (inv_pos.mpr hr),
    Measure.map_smul _ ma.aemeasurable,(measurePreserving_add_right volume x).map_eq]

theorem integralRescaled (hs : 0 < s) (k x : ℝ) (P : Law) {f : State → ℝ}
    (mf : Measurable f) :
    (∫ ν, f ν ∂rescaledLaw s k x P) = s⁻¹ * ∫ μ, f (focus s k x μ) ∂P := by
  rw [rescaledLaw,integral_smul_measure,
    integral_map (Physical.focus_meas _ _ _).aemeasurable mf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

theorem resultRescaled (hs : 0 < s) (k x : ℝ) (g : Probe) (P : Law) :
    g.result (rescaledLaw s k x P) = s⁻¹ * (pull hs k x g).result P := by
  rw [Probe.result,integralRescaled hs k x P g.measurable]
  simp_rw [testFocus hs k x]
  rfl

theorem rescaledEnvelope (hs : 0 < s) (k x : ℝ) (h : Envelope P q C) :
    Envelope (rescaledLaw s k x P) q (s⁻¹*((1+(s^(-k))^q)*C)) := by
  have hr := Real.sqrt_pos.mpr hs
  have ma : QuasiMeasurePreserving (fun y => y*Real.sqrt s+x) volume volume :=
    ⟨by fun_prop,by rw [reverseVolume hr]; exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
  have hc := h.nonneg
  refine ⟨Measure.ae_smul_measure ((ae_map_iff (Physical.focus_meas s k x).aemeasurable
    Shift.measurable_regularMeasures).mpr (h.reg.mono fun _ hw => regularFocus hw hs k x)) _,
    by positivity,?_⟩
  filter_upwards [ma.ae h.control] with y hy
  let z := y*Real.sqrt s+x
  let f (ν : State) := 1+value ν y ^ q
  let g (μ : State) := 1+value μ z ^ q
  let c := 1+(s^(-k))^q
  have cc : 0 ≤ c := by unfold c; positivity
  have mf : Measurable f := ((meas_at y).pow_const _).const_add _
  have ig : Integrable g P := hy.1
  have cmp : (f ∘ focus s k x) ≤ᵐ[P] fun μ => c * g μ := by
    filter_upwards [h.reg] with μ hμ
    simp only [Function.comp_apply,f,zoomValue hs k x hμ,Real.mul_rpow
      (Real.rpow_nonneg hs.le _) (val_nonneg _ _)]
    change 1+(s^(-k))^q * value μ z^q ≤ (1+(s^(-k))^q)*(1+value μ z^q)
    linarith [Real.rpow_nonneg (val_nonneg μ z) q,
      Real.rpow_nonneg (Real.rpow_nonneg hs.le (-k)) q]
  have ii : Integrable (f ∘ focus s k x) P := (ig.const_mul c).mono_nonneg
    (mf.comp (Physical.focus_meas _ _ _)).aestronglyMeasurable
    (ae_of_all _ fun _ => add_nonneg zero_le_one (Real.rpow_nonneg (val_nonneg _ _) _)) cmp
  have mi : Integrable f (P.map (focus s k x)) :=
    (integrable_map_measure mf.aestronglyMeasurable (Physical.focus_meas _ _ _).aemeasurable).mpr ii
  refine ⟨mi.smul_measure ENNReal.ofReal_ne_top,?_⟩
  change (∫ ν, f ν ∂rescaledLaw s k x P) ≤ s⁻¹*(c*C)
  rw [integralRescaled hs k x P mf]
  have bd := integral_mono_ae ii (ig.const_mul c) cmp
  rw [integral_const_mul] at bd
  exact mul_le_mul_of_nonneg_left (bd.trans (mul_le_mul_of_nonneg_left hy.2 cc)) (by positivity)

theorem spatialRescaled (hs : 0 < s) (k x : ℝ) (reg : ∀ᵐ μ ∂P, μ ∈ Shift.regularMeasures)
    (g : Probe) (j y : ℝ) :
    spatial (rescaledLaw s k x P) g j y =
      s⁻¹*(s^(-k))^j * spatial P (pull hs k x g) j (y*Real.sqrt s+x) := by
  rw [spatial,integralRescaled hs k x P (show Measurable (fun ν => g.test ν * value ν y ^ j) from g.measurable.mul ((meas_at y).pow_const j)),
    spatial,mul_assoc,← integral_const_mul ((s^(-k))^j)]
  apply congrArg (s⁻¹ * ·)
  apply integral_congr_ae
  filter_upwards [reg] with μ hμ
  rw [testFocus hs,zoomValue hs k x hμ,Real.mul_rpow (by positivity) (val_nonneg _ _)]
  ring

theorem rateBalance (hs : 0 < s) (e : k*(a-j)=(3-a)/2) :
    s⁻¹ * (s^(-k))^j * (Real.sqrt s)⁻¹ = (s^(-k-1/2))^a := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg hs.le,← Real.rpow_mul hs.le,
    show s⁻¹ = s^(-(1:ℝ)) by rw [Real.rpow_neg hs.le,Real.rpow_one],
    ← Real.rpow_add hs,← Real.rpow_add hs,← Real.rpow_mul hs.le]
  congr 1
  nlinarith

theorem rateRescaled [IsFiniteMeasure P] (hs : 0 < s) (x : ℝ) (e : k*(a-j)=(3-a)/2)
    (reg : ∀ᵐ μ ∂P, μ ∈ Shift.regularMeasures) (g b : Probe) :
    rate (rescaledLaw s k x P) g b j = rate P (pull hs k x g)
      (rescaledProbe hs ((s^(-k-1/2))^a) (by positivity) x b) j := by
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  let f (y : ℝ) := b.f ((y-x)/r) * spatial P (pull hs k x g) j y
  have mf : Measurable f :=
    (b.f.continuous.measurable.comp (show Measurable (fun y => (y-x)/r) by fun_prop)).mul
      (((weighted_measurable (pull hs k x g) j).stronglyMeasurable.integral_prod_left' (μ:=P)).measurable)
  have ev : (∫ y, f (y*r+x)) = r⁻¹ * ∫ y, f y := by
    rw [← integral_map (show Measurable (fun y => y*r+x) by fun_prop).aemeasurable
      mf.aestronglyMeasurable,reverseVolume hr,integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  calc
    _ = s⁻¹*(s^(-k))^j * ∫ y, f (y*r+x) := by
      rw [rate,← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      simp only [spatialRescaled hs k x reg,f,add_sub_cancel_right,mul_div_cancel_right₀ _ hr.ne']
      unfold r
      ring
    _ = _ := by
      rw [ev,← mul_assoc,show s⁻¹*(s^(-k))^j*r⁻¹ = _ from rateBalance hs e,← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      exact (mul_assoc _ _ _).symm

end Unified.Local17.Rescale

#check Unified.Local17.Rescale.rescaledLaw
#print axioms Unified.Local17.Rescale.rescaledLaw
#check Unified.Local17.Rescale.rescaledFinite
#print axioms Unified.Local17.Rescale.rescaledFinite
#check Unified.Local17.Rescale.reverseVolume
#print axioms Unified.Local17.Rescale.reverseVolume
#check Unified.Local17.Rescale.integralRescaled
#print axioms Unified.Local17.Rescale.integralRescaled
#check Unified.Local17.Rescale.resultRescaled
#print axioms Unified.Local17.Rescale.resultRescaled
#check Unified.Local17.Rescale.rescaledEnvelope
#print axioms Unified.Local17.Rescale.rescaledEnvelope
#check Unified.Local17.Rescale.spatialRescaled
#print axioms Unified.Local17.Rescale.spatialRescaled
#check Unified.Local17.Rescale.rateBalance
#print axioms Unified.Local17.Rescale.rateBalance
#check Unified.Local17.Rescale.rateRescaled
#print axioms Unified.Local17.Rescale.rateRescaled
