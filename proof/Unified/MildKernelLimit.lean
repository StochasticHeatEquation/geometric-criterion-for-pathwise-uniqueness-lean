import Unified.MildDrift
import Unified.MildKernelCut

/-! Spatial cutoff removal for backward heat tests on a compact time interval. -/
open MeasureTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Unified.MildKernel
open Unified.Clock Unified.Mild Unified.Gaussian

variable {T : ℝ≥0} {r : ℝ}

private theorem test_eventually (x : ℝ) : ∀ᶠ R : ℕ in atTop, test R x = 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  exact (eventually_ge_atTop n).mono fun _ hR => test_core (hn.le.trans (Nat.cast_le.mpr hR))

theorem pair_cut_tendsto (h : (T:ℝ) < r) (y : ℝ) (μ : FiniteMeasure ℝ)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) (T:ℝ)) :
    Tendsto (fun R => pair μ (cut R r y s)) atTop (𝓝 (pair μ (φ r y s))) := by
  obtain ⟨C,hC⟩ := regular h y
  unfold pair
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun R => ((hC R).test s hs).1.continuous.aestronglyMeasurable)
    (integrable_const C) (fun R => ae_of_all _ fun x => ((hC R).bound s hs x).1) ?_
  filter_upwards with x
  exact tendsto_const_nhds.congr' ((test_eventually x).mono fun R hR => by simp [cut,hR])

theorem good_onTime (h : (T:ℝ) < r) (y : ℝ) : Good (onTime T (φ r y)) := by
  obtain ⟨C,hC,hb⟩ := bounds h y
  refine ⟨?_, C, fun z => ?_⟩
  · have he : onTime T (φ r y) = (Prod.fst ⁻¹' Ioc 0 T).indicator
        (fun z : ℝ≥0 × ℝ => φ r y z.1 z.2) := by
      ext z
      by_cases hz : z.1 ∈ Ioc 0 T <;> simp [onTime,hz]
    rw [he]
    exact ((measurable r y).comp
      ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd)).indicator
      (measurable_fst measurableSet_Ioc)
  · unfold onTime
    by_cases hz : z.1 ∈ Ioc 0 T
    · rw [indicator_of_mem hz, Real.norm_eq_abs]
      exact (hb _ (time_mem hz.2) _).1
    · simpa [hz] using hC

theorem onTime_cut_tendsto (T : ℝ≥0) (r y : ℝ) (z : ℝ≥0 × ℝ) :
    Tendsto (fun R => onTime T (cut R r y) z) atTop (𝓝 (onTime T (φ r y) z)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [test_eventually z.2] with R hR
  simp [onTime,cut,hR]

theorem operator_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Paths.Process Ω} {J : Test → Ω → ℝ}
    (h : (T:ℝ) < r) (y : ℝ) (hJ : Operator P X T J) :
    TendstoInMeasure P (fun R => J (onTime T (cut R r y))) atTop (J (onTime T (φ r y))) := by
  obtain ⟨C,hC⟩ := regular h y
  refine hJ.limit (B := C) (fun R => ?_) (fun R z => ?_) (good_onTime h y)
    (onTime_cut_tendsto T r y)
  · have he : onTime T (cut R r y) = fun z => test R z.2 * onTime T (φ r y) z := by
      ext z
      by_cases hz : z.1 ∈ Ioc 0 T <;> simp [onTime,cut,hz]
    rw [he]
    exact ((test_smooth R).1.continuous.measurable.comp measurable_snd).mul (good_onTime h y).1
  · unfold onTime
    by_cases hz : z.1 ∈ Ioc 0 T
    · rw [indicator_of_mem hz]
      exact ((hC R).bound _ (time_mem hz.2) _).1
    · simpa [hz] using (hC R).pos

private theorem rate_tendsto (h : (T:ℝ) < r) (y : ℝ) (Y : Trajectory)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) (T:ℝ)) :
    Tendsto (fun R => rate Y (cut R r y) (cutDt R r y) s) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := regular h y
  let μ := Y s.toNNReal
  let g := deriv (deriv (φ r y s))
  have hs₁ : Tendsto (fun R => pair μ (spaceDeriv (cut R r y) s)) atTop (𝓝 (pair μ g)) := by
    unfold pair
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun R => (section_cont (hC R).lap hs).aestronglyMeasurable)
      (integrable_const C) (fun R => ae_of_all _ fun x => ((hC R).bound s hs x).2.2) ?_
    filter_upwards with x
    exact tendsto_const_nhds.congr' ((eventually_spaceDeriv r y s x).mono fun _ hx => hx.symm)
  have hs₂ : Tendsto (fun R => pair μ (cutDt R r y s)) atTop
      (𝓝 (pair μ (fun x => -(1/2:ℝ) * g x))) := by
    unfold pair
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun R => (section_cont (hC R).dt hs).aestronglyMeasurable)
      (integrable_const C) (fun R => ae_of_all _ fun x => ((hC R).bound s hs x).2.1) ?_
    filter_upwards with x
    exact tendsto_const_nhds.congr' ((test_eventually x).mono fun R hR => by simp [cutDt,g,hR])
  have he := (hs₁.const_mul (1/2:ℝ)).add hs₂
  unfold pair at he
  rw [integral_const_mul, neg_mul, add_neg_cancel] at he
  exact he

theorem rate_zero (h : (T:ℝ)<r) (y : ℝ) {Y : Trajectory} (hy : IsCadlag Y)
    (hi : ∀ R, IntegrableOn (rate Y (cut R r y) (cutDt R r y)) (Ioc (0:ℝ) T) volume) :
    Tendsto (fun R => ∫ s in Ioc (0:ℝ) T, rate Y (cut R r y) (cutDt R r y) s)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := regular h y
  obtain ⟨L,hL⟩ := below_some_level hy T
  let K := ‖(1/2:ℝ)‖ * (C * L) + C * L
  let M := volume.restrict (Ioc (0:ℝ) (T:ℝ))
  have hk : Integrable (fun _ => K) M := integrableOn_const measure_Ioc_lt_top.ne
  have hz : (∫ _ : ℝ, (0:ℝ) ∂M) = 0 := integral_zero _ _
  conv_rhs => rw [← hz]
  refine tendsto_integral_of_dominated_convergence (fun _ => K)
    (fun R => (hi R).aestronglyMeasurable) hk (fun R => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have ht := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hb := (hC R).bound s (Ioc_subset_Icc_self hs)
    have hm := mul_le_mul_of_nonneg_left (hL _ ⟨bot_le,ht⟩).le (hC R).pos
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((pairing_bound (fun x => (hb x).2.2) _).trans hm) (norm_nonneg _)
    · exact (pairing_bound (fun x => (hb x).2.1) _).trans hm
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact rate_tendsto h y Y (Ioc_subset_Icc_self hs)

end Unified.MildKernel
