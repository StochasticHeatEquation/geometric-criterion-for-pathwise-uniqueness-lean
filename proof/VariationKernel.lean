import KernelMean
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub

/- Joint measurability of the full variation measure, with no density
or uniform bound on the two masses. This allows the splice to retain
all its atoms at a finite approximation. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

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

theorem spliceMeas {A B : S → FiniteMeasure ℝ} (ma : Measurable A) (mb : Measurable B) :
    Measurable (fun w => spliceCost (A w) (B w)) :=
  (heatMomentMeas (by norm_num : (0:ℝ)<128)).comp (variationMeas ma mb)

end CriticalGeometry
