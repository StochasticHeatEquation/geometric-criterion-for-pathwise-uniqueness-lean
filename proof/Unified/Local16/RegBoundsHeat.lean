import Unified.Local18.FocusRead
import Unified.Local16.MeanMeasure
import Unified.Local16.RegBoundsTrue
open MeasureTheory ProbabilityTheory Filter Set Topology Unified SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
noncomputable section
namespace RegularizedBounds
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {u b : Paths.Field Ω} {a γ : ℝ} {T : ℝ≥0}
  {α : Stable.Index}

open Unified.Mild Unified.Gaussian Unified.HeatStart
variable {s : ℝ≥0}

open Unified.Local16 Unified.Local18.Reuse17.Physical

theorem mixed_heat_projection (data : Paths.WeakData P F a μ X u)
    (h : TrueOperator P F X) : heatProjection P F X := by
  apply projection_of_poles
  intro S _ r hr z
  obtain ⟨J,op,hJ⟩ := h S
  have hsr : (S:ℝ) < S + r := lt_add_of_pos_right _ hr
  obtain ⟨M,hm,hM⟩ := hJ _ (MildKernel.good_onTime hsr z)
  refine ⟨_,(martingale_const F P (evolve μ (S+r) z)).add hm,?_⟩
  intro t ht
  have htr := (NNReal.coe_le_coe.mpr ht).trans_lt hsr
  filter_upwards [(op.restrict ht).smoothed data.cadlag data.initial htr z,
    hM t ht (MildKernel.good_onTime htr z)] with ω hw he
  exact hw.trans (congrArg (evolve μ (S+r) z + ·) he)

theorem test_average (data : Paths.WeakData P F a μ X u)
    (h : TrueOperator P F X) (hst : s < T)
    {f : ℝ →ᵇ ℝ} (hf : Integrable f) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    Integrable (fun ω => pair (X T ω) f) P ∧
    Integrable (fun ω => pair (X s ω) (heat f ((T:ℝ)-s))) P ∧
    (∫ ω in A, pair (X T ω) f ∂P) = ∫ ω in A, pair (X s ω) (heat f ((T:ℝ)-s)) ∂P := by
  obtain ⟨J,op,hJ⟩ := h T
  obtain ⟨M,hm,hM⟩ := hJ (fun r => heat f (T-r)) (backward_good T T f)
  let c := pair μ (heat f T)
  have ht : (fun ω => pair (X T ω) f) =ᵐ[P] (fun ω => c + M T ω) := by
    filter_upwards [op.terminal data.cadlag data.initial f hf,
      hM T le_rfl (backward_good T T f)] with ω hw he
    exact hw.trans (congrArg (c + ·) he)
  have hs : (fun ω => pair (X s ω) (heat f ((T:ℝ)-s))) =ᵐ[P] (fun ω => c + M s ω) := by
    filter_upwards [(op.restrict hst.le).smoothed_average data.cadlag data.initial
      (NNReal.coe_lt_coe.mpr hst) f hf,hM s hst.le (backward_good s T f)] with ω hw he
    exact hw.trans (congrArg (c + ·) he)
  have hh := (martingale_const F P c).add hm
  refine ⟨(hh.integrable T).congr ht.symm,(hh.integrable s).congr hs.symm,?_⟩
  exact (integral_congr_ae (ae_restrict_of_ae ht)).trans ((hh.setIntegral_eq hst.le hA).symm.trans
    (integral_congr_ae (ae_restrict_of_ae hs.symm)))

theorem heat_meas (k : ℝ →ᵇ ℝ) (t : ℝ) : Measurable (Mild.heat k t) :=
  (heat_cont k).measurable.comp (measurable_prodMk_left (x := t))

theorem average_heat {Q : Measure Ω} {Y : Ω → FiniteMeasure ℝ}
    (hy : Measurable Y) (k : ℝ →ᵇ ℝ) (t : ℝ) (hn : ∀ y, 0 ≤ k y)
    (hi : Integrable (fun ω => pair (Y ω) (Mild.heat k t)) Q) :
    (∫ y, Mild.heat k t y ∂meanMeasure Q Y) = ∫ ω, pair (Y ω) (Mild.heat k t) ∂Q := by
  have hp (y) : 0 ≤ Mild.heat k t y := integral_nonneg (fun _ => hn _)
  exact mean_integral (P:=Q) (U:=Y) (g:=Mild.heat k t) hy (heat_meas k t) hp (heat_bound k t) hi

theorem average_direct {Q : Measure Ω} {Y : Ω → FiniteMeasure ℝ}
    (hy : Measurable Y) (k : ℝ →ᵇ ℝ) (hn : ∀ y, 0 ≤ k y)
    (hi : Integrable (fun ω => pair (Y ω) k) Q) :
    (∫ y, k y ∂meanMeasure Q Y) = ∫ ω, pair (Y ω) k ∂Q :=
  mean_integral (P:=Q) (U:=Y) (g:=k) hy k.continuous.measurable hn k.norm_coe_le_norm hi

theorem test_measure (data : Paths.WeakData P F a μ X u)
    (h : TrueOperator P F X) (hst : s < T) {A : Set Ω} (hA : MeasurableSet[F s] A)
    (k : ℝ →ᵇ ℝ) (hn : ∀ x, 0 ≤ k x) (hi : Integrable k) :
    (∫ y, k y ∂meanMeasure (P.restrict A) (X T)) =
      ∫ y, heat k ((T:ℝ)-s) y ∂meanMeasure (P.restrict A) (X s) := by
  obtain ⟨ht,hs,he⟩ := test_average data h hst hi hA
  have hme (t : ℝ≥0) : Measurable (X t) := (data.adapted t).mono (F.le t) le_rfl
  rw [average_direct (hme T) k hn ht.integrableOn,
    average_heat (hme s) k _ hn hs.integrableOn]
  exact he

theorem diffuse_unique {ρ ν : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (t : ℝ)
    (h : ∀ k : ℝ →ᵇ ℝ, (∀ x, 0 ≤ k x) → Integrable k →
      (∫ y, k y ∂ν) = ∫ y, heat k t y ∂ρ) : ν = diffuse t ρ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro g
  let k := g.toReal.toBoundedContinuousFunction
  simp_rw [← CompactlySupportedContinuousMap.toReal_apply g]
  change (∫ y, k y ∂ν) = ∫ y, k y ∂diffuse t ρ
  rw [diffuse_integral]
  exact h k g.toReal_nonneg g.toReal.integrable

/-- Conditional law on every past event. Both measures are unnormalized. -/
theorem conditional_measure (data : Paths.WeakData P F a μ X u)
    (h : TrueOperator P F X) (hm : Martingale (mass X) F P)
    (hst : s < T) {A : Set Ω} (hA : MeasurableSet[F s] A) :
    meanMeasure (P.restrict A) (X T) =
      diffuse ((T:ℝ)-s) (meanMeasure (P.restrict A) (X s)) := by
  have hme (t : ℝ≥0) : Measurable (X t) := data.adapted.measurable
  have hfin (t : ℝ≥0) : IsFiniteMeasure (meanMeasure (P.restrict A) (X t)) :=
    mean_finite (hme t) (hm.integrable t).integrableOn
  have : IsFiniteMeasure (meanMeasure (P.restrict A) (X T)) := hfin T
  have : IsFiniteMeasure (meanMeasure (P.restrict A) (X s)) := hfin s
  exact diffuse_unique _ (test_measure data h hst hA)

theorem density_law (μ : FiniteMeasure ℝ) {t : ℝ} (ht : 0 < t) :
    diffuse t (μ : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (evolve μ t x)) := by
  let := isFiniteMeasure_withDensity_ofReal (HeatStart.integrable μ ht).hasFiniteIntegral
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro g
  let k := g.toReal.toBoundedContinuousFunction
  simp_rw [← CompactlySupportedContinuousMap.toReal_apply g]
  change (∫ y, k y ∂diffuse t (μ : Measure ℝ)) =
    ∫ y, k y ∂volume.withDensity (fun x => ENNReal.ofReal (evolve μ t x))
  rw [diffuse_integral,integral_withDensity_eq_integral_toReal_smul
    (evolve_bounded μ ht).1.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (HeatStart.nonneg _ _ _),smul_eq_mul]
  exact (pair_heat μ k ht).symm

theorem mean_zero (data : Paths.WeakData P F a μ X u) :
    meanMeasure P (X 0) = μ := by
  have e : (fun ω => (X 0 ω : Measure ℝ)) =ᵐ[P] (fun _ => (μ : Measure ℝ)) :=
    data.initial.mono fun _ hw => congrArg FiniteMeasure.toMeasure hw
  rw [meanMeasure,Measure.bind_congr_right e,Measure.bind_const,measure_univ,one_smul]

theorem heat_law_without_fixed (data : Paths.WeakData P F a μ X u)
    (h : TrueOperator P F X) (hm : Martingale (mass X) F P) :
    Local18.HeatLaw P μ X := by
  intro T ht
  refine ⟨data.adapted.measurable,?_⟩
  have hh := conditional_measure data h hm ht MeasurableSet.univ
  rw [Measure.restrict_univ,mean_zero data,NNReal.coe_zero,sub_zero] at hh
  exact hh.trans (density_law μ (NNReal.coe_pos.mpr ht))

theorem evolve_meas (μ : FiniteMeasure ℝ) :
    Measurable (fun p : ℝ × ℝ => evolve μ p.1 p.2) := by
  have hk : Measurable (fun p : (ℝ × ℝ) × ℝ => heatKernel p.1.1 (p.1.2-p.2)) := by
    unfold heatKernel
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst)
      (by fun_prop) measurable_const
  exact (hk.stronglyMeasurable.integral_prod_right' (ν := (μ:Measure ℝ))).measurable

/-- The current density is used at almost every time only. -/
theorem field_mean (data : Paths.WeakData P F a μ X u) (law : Local18.HeatLaw P μ X)
    (T : ℝ≥0) : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict (RegularizedBounds.strip T),
      (∫⁻ ω, value u ω p ∂P) = ENNReal.ofReal (evolve μ p.1 p.2) := by
  rw [← window,Clock.spaceTime]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (value_meas data.predictable).lintegral_prod_left (evolve_meas μ).ennreal_ofReal)).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self
      (current data.adapted data.cadlag data.leftDensity)] with s hs hu
  obtain ⟨hme,hμ⟩ := law s.toNNReal (Real.toNNReal_pos.mpr hs.1)
  rw [Real.coe_toNNReal _ hs.1.le] at hμ
  have hv : Measurable (Function.uncurry (fun ω y => value u ω (s,y))) :=
    (value_meas data.predictable).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  apply (withDensity_eq_iff_of_sigmaFinite hv.lintegral_prod_left.aemeasurable
    (evolve_bounded μ hs.1).1.measurable.ennreal_ofReal.aemeasurable).mp
  rw [← hμ]
  ext A hA
  rw [Measure.bind_apply (f:=fun ω => (X s.toNNReal ω : Measure ℝ)) hA
      (measurable_subtypeVal.comp hme).aemeasurable,
    withDensity_apply _ hA,← lintegral_lintegral_swap (μ:=P) (ν:=volume.restrict A) hv.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hu] with ω hw
  rw [hw,Paths.densityMeasure,withDensity_apply _ hA]
  rfl

theorem field_mean_real (data : Paths.WeakData P F a μ X u) (law : Local18.HeatLaw P μ X)
    (T : ℝ≥0) : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict (RegularizedBounds.strip T),
      Integrable (fun ω => (u p.1.toNNReal ω p.2 : ℝ)) P ∧
      (∫ ω, (u p.1.toNNReal ω p.2 : ℝ) ∂P) = evolve μ p.1 p.2 := by
  filter_upwards [field_mean data law T] with p hp
  have hm : Measurable (fun ω => value u ω p) :=
    (value_meas data.predictable).comp (measurable_prodMk_right (y:=p))
  have hf : (∫⁻ ω, value u ω p ∂P) ≠ ∞ := hp.trans_ne ENNReal.ofReal_ne_top
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf
  have he := integral_toReal hm.aemeasurable (ae_lt_top hm hf)
  rw [hp,ENNReal.toReal_ofReal (HeatStart.nonneg _ _ _)] at he
  exact ⟨hi,he⟩

end RegularizedBounds
