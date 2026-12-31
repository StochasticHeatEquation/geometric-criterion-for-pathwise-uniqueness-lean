import Unified.Theory12.Theorems

/-! The free kernel on every positive real mesh, with the right-hand
limit at zero. Scaling to unit mesh preserves the cell probabilities. -/
noncomputable section
open MeasureTheory Filter Real Topology SheTheorem
namespace Unified.Theory12

def free (l t x y : ℝ) := kernel Set.univ l t ⌊y/l⌋ ⌊x/l⌋

theorem unit_scale (l t x y : ℝ) :
    free l t x y = density Set.univ 1 (t/l^2) (x/l) (y/l) / l := by
  simp [free, density, kernel, cell]

theorem free_integrable_real {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (y : ℝ) :
    Integrable (fun x => free l t x y) := by
  simp_rw [unit_scale]
  exact ((density_integrable Set.univ (show 0 < (1:ℕ) by decide)
    (div_nonneg ht.le (sq_nonneg l)) (y/l)).comp_div hl.ne').div_const l

theorem free_mass_real {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (y : ℝ) :
    (∫ x, free l t x y) = 1 := by
  simp_rw [unit_scale]
  rw [integral_div, Measure.integral_comp_div (fun z => density Set.univ 1 (t/l^2) z (y/l)) l,
    free_density_mass (by decide) (div_nonneg ht.le (sq_nonneg l)), smul_eq_mul,
    abs_of_pos hl, mul_one, div_self hl.ne']

theorem mesh_pos : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l := self_mem_nhdsWithin

theorem mesh_location (x : ℝ) :
    Tendsto (fun l : ℝ => l*⌊x/l⌋) (𝓝[>] 0) (𝓝 x) := by
  have h : Tendsto (fun l : ℝ => x-l) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub
      (show Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [mesh_pos] with l hl
    have hp : 0 < l := hl
    linarith [(div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x/l))]
  · filter_upwards [mesh_pos] with l hl
    have hp : 0 < l := hl
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp (Int.floor_le (x/l))

theorem symbol_real_limit (r : ℝ) :
    Tendsto (fun l => symbol l r) (𝓝[>] 0) (𝓝 (r^2/2)) := by
  have hd : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun l : ℝ => l^2*r^4/24) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hd.pow 2).mul_const (r^4)).div_const 24
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [mesh_pos] with l hl
  rw [Real.dist_eq]
  exact symbol_error hl r

theorem free_real_limit {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Tendsto (fun l => free l t x y) (𝓝[>] 0) (𝓝 (heatKernel t (x-y))) := by
  let F (l : ℝ) := integrand l t (l*⌊y/l⌋-l*⌊x/l⌋)
  have h : Tendsto (fun l => ∫ r, F l r) (𝓝[>] 0)
      (𝓝 (∫ r, cos (r*(y-x))*exp (-t*(r^2/2)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r : ℝ => exp (-(2*t/π^2)*r^2))
      (Eventually.of_forall fun _ => (integrand_measurable _ _ _).aestronglyMeasurable)
      ?_ (integrable_exp_neg_mul_sq (by positivity)) (ae_of_all _ fun r => ?_)
    · filter_upwards [mesh_pos] with l hl
      exact ae_of_all _ (integrand_bound ht.le hl _)
    · have hd : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have h₁ : ∀ᶠ l : ℝ in 𝓝[>] 0, l*r ∈ Set.Ioo (-π) π :=
        (hd.mul_const r).eventually
          (Ioo_mem_nhds (by simpa using neg_lt_zero.mpr pi_pos) (by simpa using pi_pos))
      have hc := Real.continuous_cos.continuousAt.tendsto.comp
        (((mesh_location y).sub (mesh_location x)).const_mul r)
      have he := Real.continuous_exp.continuousAt.tendsto.comp
        ((symbol_real_limit r).const_mul (-t))
      refine (hc.mul he).congr' ?_
      filter_upwards [h₁, mesh_pos] with l hl hpos
      have hp : 0 < l := hpos
      have hm : r ∈ band l := by
        rw [band, Set.mem_Ioc, div_lt_iff₀ hp, le_div_iff₀ hp, mul_comm r]
        exact ⟨hl.1, hl.2.le⟩
      unfold F integrand
      rw [Set.indicator_of_mem hm]
      rfl
  have he := tendsto_nhds_unique (free_integral_limit ht x y) (free_pointwise ht x y)
  rw [heatKernel, ite_eq_left ht, ← he]
  refine (h.div_const (2*π)).congr' ?_
  filter_upwards [mesh_pos] with l hl
  exact (inversion ht.le hl ⌊y/l⌋ ⌊x/l⌋).symm

theorem free_real_L1 {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Tendsto (fun l => ∫ x, |free l t x y - heatKernel t (x-y)|) (𝓝[>] 0) (𝓝 0) := by
  refine dominated_min_L1 (fun l x => free l t x y) ht y ?_ ?_ ?_ (fun x => free_real_limit ht x y)
  · filter_upwards [mesh_pos] with l hl
    exact free_integrable_real hl ht y
  · filter_upwards [mesh_pos] with l hl
    intro x
    rw [unit_scale]
    exact div_nonneg (density_nonneg _ _ (div_nonneg ht.le (sq_nonneg _)) _ _) (le_of_lt hl)
  · filter_upwards [mesh_pos] with l hl
    exact (free_mass_real hl ht y).le

theorem free_uniform {l t : ℝ} (hl : 0 < l) (ht : 0 < t) (x y : ℝ) :
    free l t x y ≤ cap 1 / √t :=
  (uniform_estimate ht hl Set.univ ⌊y/l⌋ ⌊x/l⌋).trans_eq (cap_scale ht)

end Unified.Theory12
