import Unified.Theory12.Pass
import Unified.CoupleCoefficients

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

open Couple (shifted shifted_measurable shifted_lipschitz)

def midpoint (n : ℕ) (x : ℝ) := (1/(n:ℝ)) * cell n x + (1/(n:ℝ))/2

theorem midpoint_limit (x : ℝ) : Tendsto (fun n => midpoint n x) atTop (𝓝 x) := by
  simpa [midpoint] using (cell_limit x).add (mesh_zero.div_const 2)

theorem midpoint_meas (n : ℕ) : Measurable (midpoint n) := by
  have hc : Measurable (cell n) := by unfold cell; apply Measurable.floor; fun_prop
  unfold midpoint
  fun_prop

variable {ξ γ : ℝ} {A : Set ℝ}

theorem midpoint_active {y : ℝ} (hy : y ∉ frontier A) (ξ γ r : ℝ) :
    ∀ᶠ n in atTop, shifted A ξ γ (midpoint n y) r = shifted A ξ γ y r := by
  rw [← Set.mem_compl_iff, compl_frontier_eq_union_interior] at hy
  rcases hy with h|h
  · filter_upwards [(midpoint_limit y).eventually (mem_interior_iff_mem_nhds.mp h)] with n hn
    simp only [shifted, Set.indicator_of_mem hn, Set.indicator_of_mem (interior_subset h)]
  · filter_upwards [(midpoint_limit y).eventually (mem_interior_iff_mem_nhds.mp h)] with n hn
    simp only [shifted, Set.indicator_of_notMem hn,
      Set.indicator_of_notMem (show y ∉ A from interior_subset h)]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {y f : α → ℝ} {u : ℕ → α → ℝ}

def emit (A : Set ℝ) (ξ γ : ℝ) (y f : α → ℝ) (z : α) := shifted A ξ γ (y z) (f z)

omit [MeasurableSpace α] in
theorem emit_bound (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (A : Set ℝ) (y f : α → ℝ)
    (z : α) : ‖emit A ξ γ y f z‖ ≤ (γ * ξ ^ (γ - 1)) * ‖f z‖ := by
  have hz : shifted A ξ γ (y z) 0 = 0 := by simp [shifted, Set.indicator]
  simpa only [emit, hz, sub_zero, Real.norm_eq_abs] using
    shifted_lipschitz A (y z) hξ hg hg' 0 (f z)

theorem emit_L2 (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (ha : MeasurableSet A) (hy : Measurable y) (hi : MemLp f 2 μ) :
    MemLp (emit A ξ γ y f) 2 μ := by
  refine (hi.norm.const_mul (γ * ξ ^ (γ - 1))).mono' ?_
    (ae_of_all _ (emit_bound hξ hg hg' _ _ _))
  exact ((shifted_measurable ha ξ γ).comp_aemeasurable
    (hy.aemeasurable.prodMk hi.aemeasurable)).aestronglyMeasurable

theorem emit_fixed (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (ha : MeasurableSet A)
    (hy : Measurable y) (hb : ∀ᵐ z ∂μ, y z ∉ frontier A) (hi : MemLp f 2 μ) :
    Tendsto (fun n => ∫ z, (emit A ξ γ (midpoint n ∘ y) f z - emit A ξ γ y f z)^2 ∂μ)
      atTop (𝓝 0) := by
  rw [← integral_zero α ℝ (μ := μ)]
  let L := γ * ξ ^ (γ - 1)
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (2*L)^2 * f z ^ 2)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ae_of_all _ fun z => ?_)
    (hi.integrable_sq.const_mul _) ?_
  · exact ((emit_L2 hξ hg hg' ha ((midpoint_meas n).comp hy) hi).sub
      (emit_L2 hξ hg hg' ha hy hi)).integrable_sq.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs,
      ← sq_abs (f z), ← Real.norm_eq_abs, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sub_le _ _).trans ((add_le_add (emit_bound hξ hg hg' _ _ _ _)
      (emit_bound hξ hg hg' _ _ _ _)).trans_eq (by unfold L; ring))
  · filter_upwards [hb] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [midpoint_active hz ξ γ (f z)] with n hn
    simp [emit, hn]

theorem emit_limit (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (ha : MeasurableSet A)
    (hy : Measurable y) (hb : ∀ᵐ z ∂μ, y z ∉ frontier A) (hi : MemLp f 2 μ)
    (hu : ∀ n, MemLp (u n) 2 μ)
    (hl : Tendsto (fun n => ∫ z, (u n z - f z)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, (emit A ξ γ (midpoint n ∘ y) (u n) z - emit A ξ γ y f z)^2 ∂μ)
      atTop (𝓝 0) := by
  let L := γ * ξ ^ (γ - 1)
  have hd := (hl.const_mul (2*L^2)).add ((emit_fixed hξ hg hg' ha hy hb hi).const_mul 2)
  simp only [mul_zero, add_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun n => integral_nonneg fun z => sq_nonneg _) (fun n => ?_)
  have hn := (midpoint_meas n).comp hy
  have he := emit_L2 hξ hg hg' ha hy hi
  have ha' := ((hu n).sub hi).integrable_sq.const_mul (2*L^2)
  have hb' := ((emit_L2 hξ hg hg' ha hn hi).sub he).integrable_sq.const_mul 2
  rw [← integral_const_mul, ← integral_const_mul]
  erw [← integral_add ha' hb']
  refine integral_mono (((emit_L2 hξ hg hg' ha hn (hu n)).sub he).integrable_sq)
    (ha'.add hb') ?_
  intro z
  let b := shifted A ξ γ (midpoint n (y z))
  let c := shifted A ξ γ (y z) (f z)
  change (b (u n z) - c)^2 ≤ 2*L^2 * (u n z - f z)^2 + 2 * (b (f z) - c)^2
  have hk : |b (u n z) - b (f z)| ≤ L * |u n z - f z| :=
    shifted_lipschitz _ _ hξ hg hg' _ _
  have hs := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs, mul_pow, sq_abs] at hs
  nlinarith only [hs, sq_nonneg (b (u n z) - b (f z) - (b (f z) - c))]

end Unified.Theory12
