import Unified.DotTakeover.RegDensityInput

/- Heat profiles from weakly convergent arbitrary finite measures, including
   singular starts. The L¹ tail uses no initial spatial moment. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Conditional (Scheme outside measurable_outside)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology Unified.Conv
namespace Group02.RegDensity
set_option maxHeartbeats 800000

open SHEUnified.Group24.WeakHeat
variable {μ : FiniteMeasure ℝ} {ν : ℕ → FiniteMeasure ℝ}

def heat (μ : FiniteMeasure ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (HeatStart.evolve μ z.1 z.2)

theorem heat_meas (μ : FiniteMeasure ℝ) : Measurable (heat μ) :=
  (u_meas μ).ennreal_ofReal

theorem heat_total (T : ℕ) (μ : FiniteMeasure ℝ) :
    (∫⁻ z, heat μ z ∂Clock.spaceTime T) = ENNReal.ofReal T * μ.toMeasure univ := by
  rw [Clock.spaceTime,lintegral_prod _ (heat_meas μ).aemeasurable]
  have h : (∫⁻ t in Ioc (0:ℝ) ((T:ℝ≥0):ℝ), ∫⁻ y, heat μ (t,y)) =
      ∫⁻ _t in Ioc (0:ℝ) ((T:ℝ≥0):ℝ), μ.toMeasure univ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [heat]
    rw [← ofReal_integral_eq_lintegral_ofReal (HeatStart.integrable μ ht.1)
      (ae_of_all _ (HeatStart.nonneg μ t)),HeatStart.mass μ ht.1,Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [h]
  simp [Real.volume_Ioc,mul_comm]

theorem heat_total_fin (T : ℕ) (μ : FiniteMeasure ℝ) :
    (∫⁻ z, heat μ z ∂Clock.spaceTime T) ≠ ∞ := by
  rw [heat_total]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem heat_total_limit (T : ℕ) (h : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun n => ∫⁻ z, heat (ν n) z ∂Clock.spaceTime T)
      atTop (𝓝 (∫⁻ z, heat μ z ∂Clock.spaceTime T)) := by
  simp_rw [heat_total,← FiniteMeasure.ennreal_mass]
  exact ENNReal.Tendsto.const_mul
    (ENNReal.continuous_coe.continuousAt.tendsto.comp
      ((FiniteMeasure.continuous_mass.tendsto _).comp h)) (.inr ENNReal.ofReal_ne_top)

theorem positive_difference (T : ℕ) (h : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun n => ∫⁻ z, heat (ν n) z - min (heat (ν n) z) (heat μ z) ∂Clock.spaceTime T)
      atTop (𝓝 0) := by
  let g := fun n z => min (heat (ν n) z) (heat μ z)
  have hm (n : ℕ) : Measurable (g n) := (heat_meas _).min (heat_meas _)
  have hi (n : ℕ) : (∫⁻ z, g n z ∂Clock.spaceTime T) ≠ ∞ :=
    ne_top_of_le_ne_top (heat_total_fin T μ) (lintegral_mono fun _ => min_le_right _ _)
  have hg : Tendsto (fun n => ∫⁻ z, g n z ∂Clock.spaceTime T) atTop
      (𝓝 (∫⁻ z, heat μ z ∂Clock.spaceTime T)) := by
    refine tendsto_lintegral_of_dominated_convergence (heat μ) hm
      (fun _ => ae_of_all _ (fun _ => min_le_right _ _)) (heat_total_fin T μ) ?_
    filter_upwards with z
    have hp : Tendsto (fun n => heat (ν n) z) atTop (𝓝 (heat μ z)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (point h z)
    simpa only [min_self] using hp.min (tendsto_const_nhds (x:=heat μ z))
  have he := (ENNReal.tendsto_sub (.inl (heat_total_fin T μ))).comp
    ((heat_total_limit T h).prodMk_nhds hg)
  rw [tsub_self] at he
  refine he.congr' (.of_forall fun n => ?_)
  exact (lintegral_sub (hm n) (hi n) (ae_of_all _ fun _ => min_le_left _ _)).symm

def heatTail (T : ℕ) (μ : FiniteMeasure ℝ) (r : ℝ) :=
  ∫⁻ z in outside r, heat μ z ∂Clock.spaceTime T

theorem one_tail (T : ℕ) (μ : FiniteMeasure ℝ) :
    Tendsto (heatTail T μ) atTop (𝓝 0) := by
  let f := fun r => (outside r).indicator (heat μ)
  have ht : Tendsto (fun r => ∫⁻ z, f r z ∂Clock.spaceTime T) atTop
      (𝓝 (∫⁻ _z, (0:ℝ≥0∞) ∂Clock.spaceTime T)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (heat μ)
      (.of_forall fun r => (heat_meas μ).indicator (measurable_outside r))
      (.of_forall fun r => ae_of_all _ fun z => ?_) (heat_total_fin T μ) ?_
    · by_cases hz : z ∈ outside r <;> simp [f,hz]
    filter_upwards with z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |z.2|] with r hr
    exact (indicator_of_notMem (show z ∉ outside r from not_lt.mpr hr) _).symm
  rw [lintegral_zero] at ht
  exact ht.congr' (.of_forall fun r => lintegral_indicator (measurable_outside r) _)

def allTail (T : ℕ) (ν : ℕ → FiniteMeasure ℝ) (r : ℝ) := ⨆ n, heatTail T (ν n) r

/-- Scheffé's positive-part argument handles all sufficiently late indices.
    The finite prefix uses individual tails. -/
theorem uniform_tail (T : ℕ) (h : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (allTail T ν) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hd := ENNReal.div_pos hε.ne' (by norm_num : (2:ℝ≥0∞) ≠ ∞)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (ENNReal.tendsto_nhds_zero.mp (positive_difference T h) _ hd)
  have early : ∀ᶠ r in atTop, ∀ n ∈ Finset.range N, heatTail T (ν n) r ≤ ε :=
    (eventually_all_finset _).mpr fun n _ => ENNReal.tendsto_nhds_zero.mp (one_tail T (ν n)) _ hε
  filter_upwards [early,ENNReal.tendsto_nhds_zero.mp (one_tail T μ) _ hd] with r hr hr'
  refine iSup_le fun n => ?_
  rcases lt_or_ge n N with hn|hn
  · exact hr n (Finset.mem_range.mpr hn)
  let d := fun z => heat (ν n) z - min (heat (ν n) z) (heat μ z)
  have hk : heatTail T (ν n) r ≤
      (∫⁻ z in outside r, d z + heat μ z ∂Clock.spaceTime T) := by
    apply lintegral_mono
    intro z
    exact (tsub_add_cancel_of_le (min_le_left (heat (ν n) z) (heat μ z))).symm.le.trans
      (add_le_add le_rfl (min_le_right _ _))
  rw [lintegral_add_right _ (heat_meas μ)] at hk
  exact hk.trans ((add_le_add ((setLIntegral_le_lintegral _ _).trans (hN n hn)) hr').trans_eq
    (ENNReal.add_halves _))

end Group02.RegDensity
