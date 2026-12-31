import Unified.Theory12.HeatSlice

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {T : ℝ} {s : ℕ → ℝ}

theorem heat_test_time (hT : 0 < T) (hs : Tendsto s atTop (𝓝 T))
    (g : ℝ →ᵇ ℝ) (y : ℝ) :
    Tendsto (fun n => ∫ x, heatKernel (s n) (x-y) * g x) atTop
      (𝓝 (∫ x, heatKernel T (x-y) * g x)) := by
  have hp := hs.eventually (lt_mem_nhds hT)
  have hh := dominated_min_L1 (fun n x => heatKernel (s n) (x-y)) hT y
    (hp.mono fun n hn => heat_integrable hn y) (Eventually.of_forall fun _ x =>
      heatKernel_nonneg _ _) (hp.mono fun n hn => (heat_mass hn y).le)
    (fun x => by
      have hc : ContinuousAt (fun t : ℝ =>
          (Real.sqrt (2*Real.pi*t))⁻¹ * Real.exp (-((x-y)^2)/(2*t))) T := by
        fun_prop (disch := positivity)
      rw [heatKernel,ite_eq_left hT]
      refine (hc.tendsto.comp hs).congr' ?_
      filter_upwards [hp] with n hn
      simp [heatKernel,hn])
  rw [tendsto_iff_dist_tendsto_zero]
  have h := hh.mul_const ‖g‖
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hp] with n hn
  have hi {t : ℝ} (ht : 0 < t) := (heat_integrable ht y).mul_bdd
    g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm)
  rw [dist_eq_norm,← integral_sub (hi hn) (hi hT),← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono ((hi hn).sub (hi hT)).norm
    (((heat_integrable hn y).sub (heat_integrable hT y)).abs.mul_const ‖g‖)
  intro x
  simp only [Pi.sub_apply]
  rw [← sub_mul,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (abs_nonneg _)

theorem line_test_time (hs : Tendsto s atTop (𝓝 T)) (ht : ∀ n, s n < T)
    (g : ℝ →ᵇ ℝ) (q : ℝ × ℝ) :
    Tendsto (fun n => lineTest (s n) g q) atTop (𝓝 (lineTest T g q)) := by
  by_cases hq : q.1 < T
  · rw [lineTest,ite_eq_left hq]
    refine (heat_test_time (sub_pos.mpr hq) (hs.sub_const q.1) g q.2).congr' ?_
    filter_upwards [hs.eventually (lt_mem_nhds hq)] with n hn
    rw [lineTest,ite_eq_left hn]
  · rw [lineTest,ite_eq_right hq]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [lineTest,ite_eq_right (show ¬q.1 < s n from fun h => hq (h.trans (ht n)))]

theorem heat_average_time (μ : Measure ℝ) [IsFiniteMeasure μ] (hT : 0 < T)
    (hs : Tendsto s atTop (𝓝 T)) (ht : ∀ n, s n ∈ Set.Ioo 0 T) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => heatAverage μ (s n) g) atTop (𝓝 (heatAverage μ T g)) := by
  have he (t : ℝ) (hp : 0 < t) : heatAverage μ t g = ∫ y, lineTest t g (0,y) ∂μ := by
    simp [heatAverage,lineTest,hp]
  simp_rw [he T hT,fun n => he (s n) (ht n).1]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
    (Eventually.of_forall fun n =>
      ((line_meas (s n) g).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun y => line_bound (s n) g (0,y))
    (integrable_const _) (ae_of_all _ fun y => line_test_time hs (fun n => (ht n).2) g (0,y))

theorem approach_time (hT : 0 < T) {Q : ℝ → Prop}
    (h : ∀ᵐ t ∂volume, t ∈ Set.Ioo 0 T → Q t) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 T) ∧ ∀ n, s n ∈ Set.Ioo 0 T ∧ Q (s n) := by
  have hh (n : ℕ) : ∃ t, t ∈ Set.Ioo (max 0 (T-1/((n:ℝ)+1))) T ∧
      (t ∈ Set.Ioo 0 T → Q t) :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (isOpen_Ioo.measure_pos volume
      (Set.nonempty_Ioo.mpr (max_lt hT (sub_lt_self _ (by positivity))))).ne'
      (ae_restrict_of_ae h)
  choose s hs he using hh
  have ht (n) : s n ∈ Set.Ioo 0 T := ⟨(max_lt_iff.mp (hs n).1).1,(hs n).2⟩
  refine ⟨s,?_,fun n => ⟨ht n,he n (ht n)⟩⟩
  have hl := tendsto_const_nhds (x := T) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (max_lt_iff.mp (hs n).1).2.le) (fun n => (ht n).2.le)

end Unified.Theory12
