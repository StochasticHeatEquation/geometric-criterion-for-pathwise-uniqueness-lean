import K3GaussianShift
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local19 Unified.Local19.AbsorptionSign
open scoped NNReal ENNReal
namespace SHEUnified.K3.White
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {α γ : ℝ} {μ : FiniteMeasure ℝ} {f : AbsorptionSign.Test}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem source_integrable (hg : γ ∈ Ioo (0:ℝ) 1) (sf : HasCompactSupport (⇑f))
    {U : Source} (mu : Measurable U) (nu : ∀ p, 0 ≤ U p)
    (iu : Integrable U slab) : Integrable (sink γ f U) slab := by
  let J := tsupport (⇑f)
  have mj : MeasurableSet J := (isClosed_tsupport _).measurableSet
  letI : IsFiniteMeasure (volume.restrict J) := ⟨by rw [Measure.restrict_apply_univ]; exact sf.measure_lt_top⟩
  have k : Integrable (J.indicator fun _ => (1:ℝ)) volume :=
    (integrable_indicator_iff mj).mpr (integrable_const _)
  have m : Measurable (sink γ f U) :=
    (f.continuous.measurable.comp measurable_snd).mul (mu.pow_const γ)
  refine (((k.comp_snd (volume.restrict T)).add iu).const_mul ‖f‖).mono'
    m.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  change ‖f p.2 * U p ^ γ‖ ≤ ‖f‖ * (J.indicator (fun _ => (1:ℝ)) p.2 + U p)
  by_cases h : p.2 ∈ J
  · rw [indicator_of_mem h,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (nu p) _)]
    refine mul_le_mul (f.norm_coe_le_norm p.2) ?_ (Real.rpow_nonneg (nu p) _) (norm_nonneg _)
    rcases le_total (U p) 1 with w|w
    · exact (Real.rpow_le_one (nu p) w hg.1.le).trans (le_add_of_nonneg_right (nu p))
    · exact (Real.rpow_le_rpow_of_exponent_le w hg.2.le).trans (by
        rw [Real.rpow_one]; exact le_add_of_nonneg_left zero_le_one)
  · have hz : f p.2 = 0 := by_contra fun hn => h (subset_tsupport _ hn)
    rw [hz,zero_mul,norm_zero,indicator_of_notMem h,zero_add]
    exact mul_nonneg (norm_nonneg _) (nu p)

theorem reader_integrable (path : Paths.PathData P F α μ X u)
    (hq : Q ≪ P) (b δ : ℝ≥0) (hd : 0 < δ)
    {U : Ω → Plane → ℝ≥0} (mu : Measurable (Function.uncurry U))
    (hu : ∀ᵐ ω ∂Q, ∀ᵐ r ∂volume.restrict T, ∀ᵐ y ∂volume,
        u (b+((δ:ℝ)*r).toNNReal) ω y = U ω (r,y)) :
    ∀ᵐ ω ∂Q, Integrable (fun p => (U ω p : ℝ)) slab := by
  have hp := NNReal.coe_pos.mpr hd
  have q : QuasiMeasurePreserving (fun r : ℝ => (b:ℝ)+δ*r) volume volume :=
    (measurePreserving_add_left volume (b:ℝ)).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hp.ne')
  have maps : MapsTo (fun r : ℝ => (b:ℝ)+δ*r) T (Ioc (0:ℝ) ((b+δ:ℝ≥0):ℝ)) :=
    fun r hr => ⟨add_pos_of_nonneg_of_pos b.2 (mul_pos hp hr.1),
      add_le_add_right (mul_le_of_le_one_right hp.le hr.2) _⟩
  filter_upwards [hq.ae_le path.cadlag,hq.ae_le (Mild.current_density path (b+δ)),hu]
    with ω hw hc he
  obtain ⟨L,hL⟩ := Clock.below_some_level hw (b+δ)
  have mw : Measurable (fun p => (U ω p : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (mu.comp (measurable_const.prodMk measurable_id))
  refine ⟨mw.aestronglyMeasurable,?_⟩
  rw [HasFiniteIntegral,slab,lintegral_prod _ mw.eNorm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono_ae (g:=fun _ => (L:ℝ≥0∞)) ?_) ?_
  · filter_upwards [(q.restrict maps).ae hc,he,ae_restrict_mem measurableSet_Ioc] with r hr h hr'
    have eq : ((b:ℝ)+δ*r).toNNReal = b+((δ:ℝ)*r).toNNReal := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (maps hr').1.le,NNReal.coe_add,Real.coe_toNNReal _ (mul_pos hp hr'.1).le]
    have h1 := hL ((b:ℝ)+δ*r).toNNReal ⟨bot_le,Real.toNNReal_le_iff_le_coe.mpr (maps hr').2⟩
    have id : (∫⁻ y, ‖(U ω (r,y) : ℝ)‖ₑ) =
        ((X ((b:ℝ)+δ*r).toNNReal ω).mass : ℝ≥0∞) := by
      rw [FiniteMeasure.ennreal_mass,hr,Paths.densityMeasure,withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ,eq]
      apply lintegral_congr_ae
      filter_upwards [h] with y hy
      rw [hy,Real.eNorm_of_nonneg (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal]
    rw [id,← ENNReal.coe_natCast,ENNReal.coe_le_coe,← NNReal.coe_le_coe,NNReal.coe_natCast]
    exact h1.le
  · rw [lintegral_const,Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (by simp) measure_Ioc_lt_top

#print axioms source_integrable
#print axioms reader_integrable
end SHEUnified.K3.White