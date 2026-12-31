import TraceEvents

/- Discharge mass conservation and the initial comparison in expected
total variation using the verified density theorem on the original paths. -/
open MeasureTheory Unified SheTheorem Set Filter SHEClosed.Actual
open scoped NNReal ENNReal Topology
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {k γ : ℝ} {μ : FiniteMeasure ℝ} {T : ℝ≥0} {qs : Set ℝ} {C : ℝ → ℝ}

theorem profileMass (ad : Adapted F X) (ht : 0 < T)
    (est : ∀ x, TerminalResult P X μ ht x k γ qs C)
    (hd : ∀ᵐ w ∂P, (X T w : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x w)) :
    Integrable (fun w => (X T w : Measure ℝ).real univ) P ∧
      (∫ w, (X T w : Measure ℝ).real univ ∂P) = (μ : Measure ℝ).real univ := by
  have p : Measurable (Function.uncurry (profile X ht)) :=
    (profile_measurable ad ht).mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  have h : Measurable (fun z : ℝ × Ω => (profile X ht z.1 z.2 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp p
  have j : Integrable (fun z : ℝ × Ω => (profile X ht z.1 z.2 : ℝ)) (volume.prod P) := by
    refine ⟨h.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [lintegral_prod _ h.eNorm.aemeasurable]
    simp_rw [fun x => mean_norm (est x).integrable (fun _ => NNReal.coe_nonneg _) (est x).mean]
    exact (mean_mass μ ht).lt_top
  have e : (fun w => (X T w : Measure ℝ).real univ) =ᵐ[P] fun w => ∫ x, (profile X ht x w : ℝ) := by
    filter_upwards [hd] with w ew
    have mx := p.comp (measurable_prodMk_right (α:=ℝ) (y:=w))
    simp only [Function.uncurry,Function.comp_def] at mx
    have l := integral_const (μ:=(X T w : Measure ℝ)) (1:ℝ)
    rw [smul_eq_mul,mul_one] at l
    rw [← l,ew,Paths.densityMeasure,integral_withDensity_eq_integral_smul mx]
    simp only [NNReal.smul_def,smul_eq_mul,mul_one]
  refine ⟨j.integral_prod_right.congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_integral_swap (f := fun x w => (profile X ht x w : ℝ)) j |>.symm]
  simp_rw [(est _).mean]
  exact HeatStart.mass μ (NNReal.coe_pos.mpr ht)

theorem heatReferenceSigned (μ : FiniteMeasure ℝ) {t : ℝ} (ht : 0 < t) :
    (heatReference μ t : Measure ℝ).toSignedMeasure = volume.withDensityᵥ (HeatStart.evolve μ t) := by
  let f := HeatStart.evolve μ t
  have cf := (HeatStart.integrable μ ht).aemeasurable
  have l : (∫⁻ x, ENNReal.ofReal (f x)) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (HeatStart.integrable μ ht)
      (ae_of_all _ (HeatStart.nonneg _ _))]
    exact ENNReal.ofReal_ne_top
  have eq := withDensityᵥ_toReal cf.ennreal_ofReal l
  simp only [ ENNReal.toReal_ofReal (HeatStart.nonneg _ _ _)] at eq
  unfold heatReference
  erw [dite_eq_left ht]
  exact eq.symm

omit [IsProbabilityMeasure P] in
theorem variationOfDensity
    (mv : ∀ T : ℝ≥0, 0 < T → AEMeasurable (fun w => variation μ (X T w) T) P)
    (lim : Tendsto (fun T : ℝ≥0 => ∫⁻ w, variation μ (X T w) T ∂P) (𝓝[>] 0) (𝓝 0)) :
    variationInput P μ X := by
  have time : Tendsto Real.toNNReal (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(show Continuous Real.toNNReal by fun_prop).continuousWithinAt.tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht using Real.toNNReal_pos.mpr ht
  have key (t : ℝ) (ht : 0 < t) :
      (fun w => variationMass (X t.toNNReal w) (heatReference μ t)) =
        (fun w => (variation μ (X t.toNNReal w) t.toNNReal).toReal) := by
    funext w
    rw [Real.coe_toNNReal _ ht.le,variationMass,heatReferenceSigned μ ht]
    rfl
  have ll := lim.comp time
  have good := ll.eventually (gt_mem_nhds (show (0:ℝ≥0∞)<∞ by simp))
  constructor
  · filter_upwards [self_mem_nhdsWithin,good] with t ht h
    have h' : 0 < t := ht
    rw [key t h']
    exact integrable_toReal_of_lintegral_ne_top (mv _ (Real.toNNReal_pos.mpr h')) h.ne
  · have cv := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞)≠∞)).comp ll
    rw [ENNReal.toReal_zero] at cv
    refine cv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h' : 0 < t := ht
    rw [key t h',integral_toReal (mv _ (Real.toNNReal_pos.mpr h'))
      (ae_of_all _ fun w => measure_lt_top _ _)]
    rfl

variable [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

theorem gaussianMassVariation (h : Gaussian.WeakSolution W γ μ X u) :
    massInput P μ X ∧ variationInput P μ X := by
  obtain ⟨d,l⟩ := gaussian_density_estimates h
  refine ⟨fun t ht => ?_,variationOfDensity (fun _ ht => (d _ ht).2.2.1) l⟩
  have hp := Real.toNNReal_pos.mpr ht
  have p := profileMass h.paths.adapted hp (fun x => ((d _ hp).2.2.2 x).1) (d _ hp).2.1
  exact ⟨p.1,p.2.le⟩

theorem stableMassVariation (h : Stable.LocalWeakSolution D γ μ X u) :
    massInput P μ X ∧ variationInput P μ X := by
  obtain ⟨d,l⟩ := stable_density_estimates h
  refine ⟨fun t ht => ?_,variationOfDensity (fun _ ht => (d _ ht).2.2.1) l⟩
  have hp := Real.toNNReal_pos.mpr ht
  have p := profileMass h.paths.adapted hp (fun x => ((d _ hp).2.2.2 x).1) (d _ hp).2.1
  exact ⟨p.1,p.2.le⟩

end CriticalGeometry
