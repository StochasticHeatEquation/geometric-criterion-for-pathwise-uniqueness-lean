import Unified.RegularBase
import Unified.RenewRestart
import Unified.RegularEndpointMoment

/-! Fatou trace bound for a predictable density. The passage to current
values takes place on the full time-sample product. A canonical continuous
representative then allows a second exchange with Lebesgue space-time. -/
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Regular
open Unified.Paths Unified.HeatStart Unified.Shift

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ} {u : Paths.Field Ω} {α : ℝ}

/-- A bounded continuous minorant which agrees at x suffices for the lower trace. -/
theorem profile_lower {μ : FiniteMeasure ℝ} {v : ℝ → ℝ≥0} (hv : Continuous v)
    (he : (μ : Measure ℝ) = densityMeasure v) (x : ℝ) {j : ℝ} (hj : 0 < j) :
    (v x : ℝ≥0∞)^j ≤ liminf (fun k : ℕ =>
      ENNReal.ofReal |evolve μ (1/((k:ℝ)+1)) x| ^ j) atTop := by
  let f : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun y => min (v y : ℝ) (v x))
    ((NNReal.continuous_coe.comp hv).min continuous_const) (v x) (fun y => by
      rw [Real.norm_of_nonneg (by positivity)]; exact min_le_right _ _)
  have hc : Continuous (fun r => Mild.heat f r x) :=
    (Mild.heat_cont f).comp (continuous_id.prodMk continuous_const)
  have hl : Tendsto (fun k : ℕ => Mild.heat f (1/((k:ℝ)+1)) x) atTop (𝓝 (v x : ℝ)) := by
    have hx : Mild.heat f 0 x = (v x : ℝ) := (Mild.heat_zero f x).trans (min_self _)
    simpa only [hx,Function.comp_def] using
      (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hh : Tendsto (fun k : ℕ => ENNReal.ofReal (Mild.heat f (1/((k:ℝ)+1)) x)^j)
      atTop (𝓝 ((v x : ℝ≥0∞)^j)) := by
    simpa only [ENNReal.ofReal_coe_nnreal,Function.comp_def] using
      (ENNReal.continuous_rpow_const (y:=j)).continuousAt.tendsto.comp
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl)
  refine hh.liminf_eq.symm.le.trans (liminf_le_liminf (Eventually.of_forall fun k => ?_))
  apply ENNReal.rpow_le_rpow _ hj.le
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (le_abs_self _)
  let t := 1 / ((k:ℝ)+1)
  have ht : 0 < t := by unfold t; positivity
  change Mild.heat f t x ≤ evolve μ t x
  have hi : Integrable (fun y => heatKernel t (x-y)) (densityMeasure v) :=
    he ▸ slice_integrable μ ht x
  have hg := (integrable_withDensity_iff_integrable_smul hv.measurable).mp hi
  unfold Mild.heat evolve
  rw [← kernel_scaling f ht x,he,densityMeasure,integral_withDensity_eq_integral_smul hv.measurable]
  have hf : Integrable (fun y => heatKernel t (y-x) * f y) := by
    have hsym (y : ℝ) : heatKernel t (y-x) = heatKernel t (x-y) := by
      rw [← neg_sub x y,heatKernel_neg]
    simp_rw [hsym]
    exact (integrable_heatKernel_sub ht x).mul_bdd f.continuous.aestronglyMeasurable
      (ae_of_all _ f.norm_coe_le_norm)
  apply integral_mono hf hg
  intro y
  simp only [NNReal.smul_def,smul_eq_mul]
  rw [← neg_sub x y,heatKernel_neg,mul_comm (v y : ℝ)]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (heatKernel_nonneg _ _)

private theorem joint_field (hu : PredictableField F.predictable u) :
    Measurable (fun p : Ω × ℝ × ℝ => u p.2.1.toNNReal p.1 p.2.2) := by
  have h : F.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun A hA => (measurableSet_singleton _).prod (F.le _ A hA))
      (fun i A hA => measurableSet_Ioi.prod (F.le i A hA))
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono h le_rfl) le_rfl
  exact hm.comp (((measurable_real_toNNReal.comp measurable_snd.fst).prodMk
    measurable_fst).prodMk measurable_snd.snd)

variable [IsProbabilityMeasure P]

theorem trace_profile (h : RandomPaths P F α ξ X u) (htyp : TypicalDelay P X) :
    ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 → ∀ᵐ ω ∂P,
      X p.1.toNNReal ω ∈ regularMeasures ∧
      u p.1.toNNReal ω p.2 = recoveredProfile (X p.1.toNNReal ω) p.2 := by
  obtain ⟨Y,hm,he⟩ := path_version (fun s => (h.adapted s).mono (F.le _) le_rfl) h.cadlag
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hr : ∀ᵐ ω ∂P, ∀ᵐ s ∂ν, Y s.toNNReal ω ∈ regularMeasures := by
    refine (Measure.ae_ae_comm ?_).mpr ?_
    · exact (hm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst))
        measurable_regularMeasures
    filter_upwards [htyp] with s hs
    obtain ⟨v,_,hv⟩ := hs
    filter_upwards [he,hv] with ω heω hvω
    rw [← heω]
    exact ⟨v ω,hvω⟩
  let Q (ω : Ω) (p : ℝ × ℝ) := Y p.1.toNNReal ω ∈ regularMeasures ∧
    u p.1.toNNReal ω p.2 = recoveredProfile (Y p.1.toNNReal ω) p.2
  have hQ : MeasurableSet {z : Ω × ℝ × ℝ | Q z.1 z.2} := by
    have hy : Measurable (fun z : Ω × ℝ × ℝ => Y z.2.1.toNNReal z.1) :=
      hm.comp ((measurable_real_toNNReal.comp measurable_snd.fst).prodMk measurable_fst)
    have hev : Continuous (fun z : C(ℝ,ℝ≥0) × ℝ => z.1 z.2) := by fun_prop
    exact (hy measurable_regularMeasures).inter (measurableSet_eq_fun (joint_field h.predictable)
      (hev.measurable.comp ((measurable_recover.comp hy).prodMk measurable_snd.snd)))
  have hp : ∀ᵐ p ∂ν.prod (volume : Measure ℝ), ∀ᵐ ω ∂P, Q ω p := by
    apply (Measure.ae_ae_comm hQ).mp
    filter_upwards [hr,h.cadlag,Measure.ae_ae_of_ae_prod h.leftDensity,he] with ω hw hc hu heω
    refine (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hQ)).mpr ?_
    filter_upwards [hw,hu,ae_restrict_of_ae (Mild.current_eq_left hc)] with s hs hds hcs
    have hd : densityMeasure (u s.toNNReal ω) = densityMeasure (recoveredProfile (Y s.toNNReal ω)) :=
      hds.symm.trans ((congrArg FiniteMeasure.toMeasure (hcs.symm.trans (heω _))).trans (recover_spec hs))
    have hm' : Measurable (u s.toNNReal ω) :=
      (joint_field h.predictable).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hv := (withDensity_eq_iff_of_sigmaFinite hm'.coe_nnreal_ennreal.aemeasurable
      (recoveredProfile (Y s.toNNReal ω)).continuous.measurable.coe_nnreal_ennreal.aemeasurable).mp hd
    filter_upwards [hv] with x hx
    exact ⟨hs, ENNReal.coe_injective hx⟩
  have hv : ν.prod (volume : Measure ℝ) = volume.restrict (Ioi (0:ℝ) ×ˢ univ) := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  rw [hv,ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)] at hp
  filter_upwards [hp] with p hp' hs
  filter_upwards [hp' ⟨hs,mem_univ _⟩,he] with ω hw heω
  rw [heω]
  exact hw

/-- The restriction in the moment and its lower approximation is identical.
No stopping time or measurability condition on τ is needed for this bound. -/
theorem trace_le (h : RandomPaths P F α ξ X u) (htyp : TypicalDelay P X)
    (τ : Ω → WithTop ℝ≥0) {j : ℝ} (hj : 0 < j) :
    ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.1 → moment P τ u j p ≤
      liminf (fun k : ℕ => ∫⁻ ω in {ω | (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω},
        ENNReal.ofReal |evolve (X p.1.toNNReal ω) (1/((k:ℝ)+1)) p.2| ^ j ∂P) atTop := by
  filter_upwards [trace_profile h htyp] with p hp hs
  let f (k : ℕ) (ω : Ω) :=
    ENNReal.ofReal |evolve (X p.1.toNNReal ω) (1/((k:ℝ)+1)) p.2| ^ j
  have hm (k : ℕ) : Measurable (f k) :=
    (continuous_abs.measurable.comp (Endpoint.measurable_evolve
      ((h.adapted p.1.toNNReal).mono (F.le _) le_rfl)
      (by positivity : 0 < 1/((k:ℝ)+1)) p.2)).ennreal_ofReal.pow_const j
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hm)
  filter_upwards [ae_restrict_of_ae (hp hs)] with ω hw
  unfold Clock.power
  rw [hw.2]
  exact profile_lower (recoveredProfile _).continuous (recover_spec hw.1) p.2 hj

end Unified.Regular
