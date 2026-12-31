import Unified.Theory05.GridMesh

noncomputable section
namespace Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {τ σ : Ω → WithTop ℝ≥0}

variable {a g : ℝ≥0 → ℝ}

def primitive (a g : ℝ≥0 → ℝ) (u : ℝ≥0) :=
  ∫ r in Ioc (0:ℝ) u, g r.toNNReal ∂clockMeasure a

theorem delta (hm : Monotone a) (hc : Continuous a) (hg : Continuous g) (hst : s ≤ t) :
    primitive a g t - primitive a g s =
      ∫ r in Ioc (s:ℝ) t, g r.toNNReal ∂clockMeasure a := by
  have hg' := hg.comp continuous_real_toNNReal
  unfold primitive clockMeasure
  rw [dite_eq_left ⟨hm,hc⟩]
  rw [← intervalIntegral.integral_of_le t.coe_nonneg,← intervalIntegral.integral_of_le s.coe_nonneg,
    ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst),
    sub_eq_iff_eq_add']
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hg'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)).symm

theorem step_bound (hm : Monotone a) (hc : Continuous a) (hg : Continuous g) (hst : s ≤ t)
    {v D : ℝ} (hb : ∀ u ∈ Icc s t, |g u - v| ≤ D) :
    |primitive a g t - primitive a g s - v * (a t - a s)| ≤ D * (a t - a s) := by
  rw [delta hm hc hg hst]
  unfold clockMeasure
  rw [dite_eq_left ⟨hm,hc⟩,← charge _ hm hc hst]
  let μ := (integrator a hm hc).measure
  let I := Ioc (s:ℝ) t
  have hf : μ I < ∞ := measure_Ioc_lt_top
  have hi : IntegrableOn (fun r : ℝ => g r.toNNReal) I μ :=
    (hg.comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : v * μ.real I = ∫ _ in I, v ∂μ := by rw [setIntegral_const,smul_eq_mul,mul_comm]
  rw [he,← integral_sub hi (integrableOn_const hf.ne),← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const_ae hf
  filter_upwards [ae_restrict_mem (μ := μ) (show MeasurableSet I from measurableSet_Ioc)] with r hr
  rw [Real.norm_eq_abs]
  exact hb _ ⟨by simpa using Real.toNNReal_mono hr.1.le, by simpa using Real.toNNReal_mono hr.2⟩

theorem approx (M : Mesh s t) (hm : Monotone a) (hc : Continuous a) (hg : Continuous g) :
    Tendsto (M.total (fun u v => g u * (a v - a u))) atTop
      (𝓝 (primitive a g t - primitive a g s)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp : 0 < a t - a s + 1 := by linarith [hm M.order]
  let D := ε / (a t - a s + 1)
  have hd : 0 < D := div_pos he hp
  filter_upwards [M.osc hg hd] with k hk
  rw [dist_comm,Real.dist_eq,← M.telescope (primitive a g) k]
  have hb : D * (a t - a s) < ε := by
    nlinarith [(div_mul_cancel₀ ε hp.ne' : D * (a t - a s + 1) = ε)]
  apply lt_of_le_of_lt _ hb
  rw [← M.telescope a k]
  unfold Mesh.total
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
  have hii := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact step_bound hm hc hg (M.ends k i hii).2.1 (fun u hu => (hk i hii u hu).le)

#print axioms approx
end Theory05.Walsh.Grid
