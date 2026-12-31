import Unified.Local20.Jordan
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! Local adapter for the separately built geometry tree at 24c8b2aa.
The variation kernel argument is from VariationKernel.lean and the affine
pushforward conventions are those of SignedIdentity.lean. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open ProbabilityTheory

noncomputable def variationState (ν ξ : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  ⟨((ν : Measure ℝ).toSignedMeasure - (ξ : Measure ℝ).toSignedMeasure).totalVariation,
    inferInstance⟩

theorem densityRelative {μ ν : Measure ℝ} [IsFiniteMeasure ν]
    {f : ℝ → ℝ≥0∞} (mf : Measurable f) (d : μ.withDensity f = ν) :
    Integrable (fun x => (f x).toReal) μ ∧
      μ.withDensityᵥ (fun x => (f x).toReal) = ν.toSignedMeasure := by
  have fin : (∫⁻ x, f x ∂μ) ≠ ∞ := by
    have e := measure_ne_top ν univ
    rw [← d,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at e
    exact e
  refine ⟨integrable_toReal_of_lintegral_ne_top mf.aemeasurable fin,?_⟩
  have : IsFiniteMeasure (μ.withDensity f) := by rw [d]; infer_instance
  exact (withDensityᵥ_toReal mf.aemeasurable fin).trans (Measure.toSignedMeasure_congr d)

variable {S : Type*} [MeasurableSpace S]

theorem finiteVariationMeas (K L : Kernel S ℝ) [IsFiniteKernel K] [IsFiniteKernel L] :
    Measurable (fun w => ((K w).toSignedMeasure - (L w).toSignedMeasure).totalVariation) := by
  let f := fun w x => ((K.rnDerivAux (K+L) w x).toNNReal : ℝ≥0∞)
  let g := fun w x => ((1 - K.rnDerivAux (K+L) w x).toNNReal : ℝ≥0∞)
  let d := fun w x => ‖(f w x).toReal - (g w x).toReal‖ₑ
  have mf : Measurable (Function.uncurry f) :=
    (measurable_real_toNNReal.comp (K.measurable_rnDerivAux (K+L))).coe_nnreal_ennreal
  have mg : Measurable (Function.uncurry g) :=
    (measurable_real_toNNReal.comp
      (measurable_const.sub (K.measurable_rnDerivAux (K+L)))).coe_nnreal_ennreal
  have md : Measurable (Function.uncurry d) := (mf.ennreal_toReal.sub mg.ennreal_toReal).eNorm
  have e (w : S) :
      ((K w).toSignedMeasure - (L w).toSignedMeasure).totalVariation =
        ((K+L).withDensity d) w := by
    have ef : ((K+L) w).withDensity (f w) = K w := by
      rw [← Kernel.withDensity_apply _ mf,show (K+L).withDensity f = K from
        Kernel.withDensity_rnDerivAux K L]
    have eg : ((K+L) w).withDensity (g w) = L w := by
      rw [← Kernel.withDensity_apply _ mg,show (K+L).withDensity g = L from
        Kernel.withDensity_one_sub_rnDerivAux K L]
    obtain ⟨i,p⟩ := densityRelative (mf.comp (measurable_prodMk_left (x:=w))) ef
    obtain ⟨j,q⟩ := densityRelative (mg.comp (measurable_prodMk_left (x:=w))) eg
    rw [SignedMeasure.totalVariation_eq_variation,← p,← q,← withDensityᵥ_sub i j,
      Measure.variation_withDensityᵥ (i.sub j),Kernel.withDensity_apply _ md]
    rfl
  simp_rw [e]
  exact Kernel.measurable _

noncomputable def clipKernel {A : S → FiniteMeasure ℝ} (ma : Measurable A) (n : ℕ) : Kernel S ℝ :=
  ⟨fun w => if (A w : Measure ℝ) univ ≤ n then (A w : Measure ℝ) else 0,by
    have m : Measurable (fun w => (A w : Measure ℝ)) := ma.subtypeVal
    exact Measurable.ite (measurableSet_le
      ((Measure.measurable_coe MeasurableSet.univ).comp m) measurable_const) m measurable_const⟩

theorem clipFinite {A : S → FiniteMeasure ℝ} (ma : Measurable A) (n : ℕ) :
    IsFiniteKernel (clipKernel ma n) := by
  refine ⟨n,by finiteness,fun w => ?_⟩
  change (if (A w : Measure ℝ) univ ≤ n then (A w : Measure ℝ) else 0) univ ≤ n
  split
  · assumption
  · simp

theorem clipEventually {A : S → FiniteMeasure ℝ} (ma : Measurable A) (w : S) :
    ∀ᶠ n in atTop, clipKernel ma n w = (A w : Measure ℝ) := by
  obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt (measure_ne_top (A w : Measure ℝ) univ)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ite_eq_left (hN.le.trans (Nat.cast_le.mpr hn))

theorem variationMeas {A B : S → FiniteMeasure ℝ} (ma : Measurable A) (mb : Measurable B) :
    Measurable (fun w => variationState (A w) (B w)) := by
  let ca : ∀ n, IsFiniteKernel (clipKernel ma n) := clipFinite ma
  let cb : ∀ n, IsFiniteKernel (clipKernel mb n) := clipFinite mb
  let f := fun n w => ((clipKernel ma n w).toSignedMeasure -
    (clipKernel mb n w).toSignedMeasure).totalVariation
  have mf (n) : Measurable (f n) := by
    exact finiteVariationMeas _ _
  suffices Measurable (fun w => (variationState (A w) (B w) : Measure ℝ)) from this.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro U mu
  apply measurable_of_tendsto_metrizable (fun n => (Measure.measurable_coe mu).comp (mf n))
  apply tendsto_pi_nhds.mpr
  intro w
  apply tendsto_const_nhds.congr'
  filter_upwards [clipEventually ma w, clipEventually mb w] with n hn hm
  simp only [f,Function.comp_apply,Measure.toSignedMeasure_congr hn,Measure.toSignedMeasure_congr hm]
  rfl


noncomputable def zoomLaw (ν : Measure ℝ) (h k x : ℝ) :=
  ENNReal.ofReal (h ^ (-k-1/2)) • ν.map (fun z => (z-x)/Real.sqrt h)

noncomputable def zoomSigned (ν ξ : FiniteMeasure ℝ) (h k x : ℝ) : SignedMeasure ℝ :=
  h ^ (-k-1/2) • ((ν : Measure ℝ).toSignedMeasure -
    (ξ : Measure ℝ).toSignedMeasure).map (fun z => (z-x)/Real.sqrt h)

theorem zoomVariation (ν ξ : FiniteMeasure ℝ) {h : ℝ} (hh : 0 < h) (k x : ℝ) :
    (zoomSigned ν ξ h k x).totalVariation = zoomLaw (variationState ν ξ) h k x := by
  have inj : MeasurableEmbedding (fun z : ℝ => (z-x)/Real.sqrt h) := by
    have p := (Real.sqrt_pos.mpr hh).ne'
    let e : ℝ ≃ᵐ ℝ :=
      { toFun := fun z => (z-x)/Real.sqrt h
        invFun := fun y => x + Real.sqrt h * y
        left_inv := by intro z; field_simp; ring
        right_inv := by intro y; field_simp; ring
        measurable_toFun := by change Measurable fun z : ℝ => (z-x)/Real.sqrt h; fun_prop
        measurable_invFun := by change Measurable fun y : ℝ => x + Real.sqrt h * y; fun_prop }
    exact e.measurableEmbedding
  rw [SignedMeasure.totalVariation_eq_variation,zoomSigned,VectorMeasure.variation_smul,
    inj.variation_map,zoomLaw,variationState]
  simp only [SignedMeasure.totalVariation_eq_variation]
  have he : (↑‖h ^ (-k-1/2)‖₊ : ℝ≥0∞) = ENNReal.ofReal (h ^ (-k-1/2)) := by
    change ‖h ^ (-k-1/2)‖ₑ = _
    rw [← ofReal_norm,Real.norm_of_nonneg (by positivity)]
  rw [← he]
  rfl


theorem heatScale {h : ℝ} (hh : 0 < h) (y : ℝ) :
    heatKernel 1 (y / Real.sqrt h) = Real.sqrt h * heatKernel h y := by
  simp only [heatKernel, ite_eq_left hh, ite_eq_left zero_lt_one, mul_one,
    div_pow, Real.sq_sqrt hh.le, Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity)]
  rw [show -(y ^ 2 / h) / 2 = -(y ^ 2) / (2 * h) by ring]
  have hs := (Real.sqrt_pos.mpr hh).ne'
  field_simp

theorem heatZoomKernel {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (x y z : ℝ) :
    heatKernel r (y - (z-x)/Real.sqrt h) =
      Real.sqrt h * heatKernel (h*r) (x+Real.sqrt h*y-z) := by
  have t := heatScale (mul_pos hh hr) (x+Real.sqrt h*y-z)
  rw [Real.sqrt_mul hh.le,mul_assoc,show (x+Real.sqrt h*y-z)/(Real.sqrt h*Real.sqrt r) =
    (y - (z-x)/Real.sqrt h)/Real.sqrt r by field_simp; ring,heatScale hr] at t
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr hr).ne' (by rw [t]; ring)

theorem heatZoom (ν : FiniteMeasure ℝ) {h r : ℝ} (hh : 0 < h) (hr : 0 < r) (k x y : ℝ) :
    (∫ z, heatKernel r (y-z) ∂zoomLaw ν h k x) =
      h^(-k) * HeatStart.evolve ν (h*r) (x+Real.sqrt h*y) := by
  rw [zoomLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map (by fun_prop)
      (show Continuous (fun z => heatKernel r (y-z)) from (continuous_heatKernel hr).comp (continuous_const.sub continuous_id)).aestronglyMeasurable]
  simp_rw [heatZoomKernel hh hr,integral_const_mul]
  rw [← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_add hh,sub_add_cancel]
  rfl



end Unified.Local20.Window

#check Unified.Local20.Window.variationMeas
#check Unified.Local20.Window.zoomVariation
#print axioms Unified.Local20.Window.variationMeas
#print axioms Unified.Local20.Window.zoomVariation
#print axioms Unified.Local20.Window.heatZoom
