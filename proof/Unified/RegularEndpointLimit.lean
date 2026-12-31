import Unified.RegularEndpointGrid

/-! A continuous density from arbitrarily fine heat regularizations with a
common dyadic modulus. Each measure supplies its own mass bound. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift.Endpoint
open Unified.HeatStart Unified.Mild Unified.Paths

def lag (j : ℕ) : ℝ := 1 / (j+1:ℝ)
lemma lag_mem (j : ℕ) : lag j ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold lag; positivity, div_le_self zero_le_one (by simp)⟩

variable (μ : FiniteMeasure ℝ)

def profile (j : ℕ) : C(ℝ,ℝ≥0) :=
  ⟨fun x => (evolve μ (lag j) x).toNNReal,
    continuous_real_toNNReal.comp (evolve_bounded μ (lag_mem j).1).1⟩

@[simp] lemma profile_coe (j : ℕ) (x : ℝ) :
    (profile μ j x : ℝ) = evolve μ (lag j) x :=
  Real.coe_toNNReal _ (HeatStart.nonneg _ _ _)

def smooth (j : ℕ) : FiniteMeasure ℝ :=
  ⟨densityMeasure (profile μ j),by
    apply isFiniteMeasure_withDensity
    change (∫⁻ x, ENNReal.ofReal (evolve μ (lag j) x)) ≠ ∞
    exact (HeatStart.integrable μ (lag_mem j).1).lintegral_lt_top.ne⟩

lemma smooth_limit : Tendsto (smooth μ) atTop (𝓝 μ) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have he (j : ℕ) : (∫ x, f x ∂(smooth μ j : Measure ℝ)) =
      Gaussian.pair μ (heat f (lag j)) := by
    change (∫ x, f x ∂densityMeasure (profile μ j)) = _
    rw [densityMeasure,integral_withDensity_eq_integral_smul (profile μ j).continuous.measurable]
    simp only [NNReal.smul_def,smul_eq_mul,profile_coe]
    exact pair_heat μ f (lag_mem j).1
  simp_rw [he]
  have hl : Tendsto lag atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [Function.comp_def,show heat f 0 = f from funext (heat_zero f),Gaussian.pair] using
    ((pair_heat_cont μ f).tendsto _).comp hl

private theorem profile_bound {K : Set C(ℝ,ℝ≥0)}
    (he : Equicontinuous (fun v : K => (v.val : ℝ → ℝ≥0)))
    (hk : ∀ v ∈ K, ∃ j, v = profile μ j) (x : ℝ) :
    ∃ b : ℝ≥0, ∀ v ∈ K, v x ≤ b := by
  obtain ⟨δ,hδ,hd⟩ := Metric.equicontinuousAt_iff.mp (he x) 1 one_pos
  let d := δ/2
  have hp : 0 < d := half_pos hδ
  refine ⟨((μ:Measure ℝ).real univ / d + 1).toNNReal,?_⟩
  intro v hv
  obtain ⟨j,rfl⟩ := hk v hv
  let f := evolve μ (lag j)
  have hi : Integrable f := HeatStart.integrable μ (lag_mem j).1
  have hb : (∫ _ : ℝ in Ioc x (x+d), (f x - 1)) ≤ ∫ z in Ioc x (x+d), f z := by
    refine integral_mono_ae (integrableOn_const) hi.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hd' : dist y x < δ := by
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hy.1)]
      exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr hy.2) (half_lt_self hδ)
    have hh := hd y hd' ⟨profile μ j,hv⟩
    simp only [NNReal.dist_eq,profile_coe] at hh
    change f x - 1 ≤ f y
    have hh' : f x - f y < 1 := (abs_lt.mp hh).2
    linarith
  have ha := hb.trans (setIntegral_le_integral hi (ae_of_all _ (HeatStart.nonneg μ _)))
  rw [setIntegral_const,Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left hp.le,
    smul_eq_mul,show (∫ z, f z) = _ from HeatStart.mass μ (lag_mem j).1] at ha
  apply NNReal.coe_le_coe.mp
  rw [profile_coe]
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  exact sub_le_iff_le_add.mp ((le_div_iff₀' hp).mpr ha)

theorem regular_of_frequent {ρ : ℝ} {N : ℕ} (hr : 0 < ρ) (hr' : ρ < 1)
    (h : ∃ᶠ j in atTop, Controlled ρ N (evolve μ (lag j))) : μ ∈ regularMeasures := by
  let K : Set C(ℝ,ℝ≥0) := {v | ∃ j, v = profile μ j ∧ Controlled ρ N (evolve μ (lag j))}
  have he : Equicontinuous (fun v : K => (v.val : ℝ → ℝ≥0)) := by
    apply equicontinuous (N:=N) hr hr'
    rintro _ ⟨j,rfl,hj⟩
    simpa only [profile_coe] using hj
  have hb := profile_bound μ he (by rintro _ ⟨j,rfl,_⟩; exact ⟨j,rfl⟩)
  have hc := closed_density_profiles (compact_profile_closure he hb)
  obtain ⟨v,_,hv⟩ := hc.mem_of_frequently_of_tendsto
    (h.mono fun j hj => ⟨profile μ j,subset_closure (show profile μ j ∈ K from ⟨j,rfl,hj⟩),rfl⟩)
    (smooth_limit μ)
  exact ⟨v,v.continuous,hv⟩

end Unified.Shift.Endpoint
