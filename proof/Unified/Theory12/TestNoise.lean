import Unified.Theory12.Lag
import Unified.Theory12.Theorems

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

/-- The index shift keeps every grid nonempty. At the observation time the noise
integrand is set to zero, on a deterministic null time slice. -/
def gridTest (n : ℕ) (v : ℝ) (g : ℝ →ᵇ ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.1 < v then test (n+1) (v-q.1) g q.2 else 0

def lineTest (v : ℝ) (g : ℝ →ᵇ ℝ) (q : ℝ × ℝ) : ℝ :=
  if q.1 < v then ∫ x, heatKernel (v-q.1) (x-q.2) * g x else 0

theorem grid_meas (n : ℕ) (v : ℝ) (g : ℝ →ᵇ ℝ) : Measurable (gridTest n v g) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      density (box (n+1)) (n+1) (v-z.1.1) z.2 z.1.2 * g z.2) :=
    (density_joint _ (measurable_const.sub measurable_fst.fst) measurable_snd
      measurable_fst.snd).mul (g.continuous.measurable.comp measurable_snd)
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    hm.stronglyMeasurable.integral_prod_right'.measurable measurable_const

theorem line_meas (v : ℝ) (g : ℝ →ᵇ ℝ) : Measurable (lineTest v g) := by
  have hm : Measurable (fun z : (ℝ × ℝ) × ℝ =>
      heatKernel (v-z.1.1) (z.2-z.1.2) * g z.2) :=
    (heat_joint (measurable_const.sub measurable_fst.fst) measurable_snd
      measurable_fst.snd).mul (g.continuous.measurable.comp measurable_snd)
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    hm.stronglyMeasurable.integral_prod_right'.measurable measurable_const

theorem grid_bound (n : ℕ) (v : ℝ) (g : ℝ →ᵇ ℝ) (q : ℝ × ℝ) :
    ‖gridTest n v g q‖ ≤ ‖g‖ := by
  unfold gridTest
  split
  · next h => exact test_bound (Nat.succ_pos _) (sub_pos.mpr h) g _
  · simp

theorem grid_limit (v : ℝ) (g : ℝ →ᵇ ℝ) (q : ℝ × ℝ) :
    Tendsto (fun n => gridTest n v g q) atTop (𝓝 (lineTest v g q)) := by
  unfold gridTest lineTest
  split
  · next h => exact (test_limit (sub_pos.mpr h) g q.2).comp (tendsto_add_atTop_nat 1)
  · exact tendsto_const_nhds

theorem line_bound (v : ℝ) (g : ℝ →ᵇ ℝ) (q : ℝ × ℝ) :
    ‖lineTest v g q‖ ≤ ‖g‖ :=
  le_of_tendsto (grid_limit v g q).norm (Eventually.of_forall fun n => grid_bound n v g q)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {q : α → ℝ × ℝ} {f : α → ℝ} {u : ℕ → α → ℝ}

theorem weight_L2 {b : ℝ × ℝ → ℝ} {C : ℝ} (hb : Measurable b) (hC : ∀ z, ‖b z‖ ≤ C)
    (hq : Measurable q) (hi : MemLp f 2 μ) :
    MemLp (fun z => b (q z) * f z) 2 μ := by
  refine (hi.norm.const_mul C).mono'
    (((hb.comp hq).aestronglyMeasurable).mul hi.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

theorem test_fixed (v : ℝ) (g : ℝ →ᵇ ℝ) (hq : Measurable q) (hi : MemLp f 2 μ) :
    Tendsto (fun n => ∫ z, (gridTest n v g (q z) * f z - lineTest v g (q z) * f z)^2 ∂μ)
      atTop (𝓝 0) := by
  rw [← integral_zero α ℝ (μ := μ)]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (2*‖g‖)^2 * f z ^ 2)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ae_of_all _ fun z => ?_)
    (hi.integrable_sq.const_mul _) (ae_of_all _ fun z => ?_)
  · exact ((weight_L2 (grid_meas n v g) (grid_bound n v g) hq hi).sub
      (weight_L2 (line_meas v g) (line_bound v g) hq hi)).integrable_sq.aestronglyMeasurable
  · rw [← sub_mul, mul_pow, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      ((add_le_add (grid_bound n v g _) (line_bound v g _)).trans_eq (by ring))) _
  · simpa using (((grid_limit v g (q z)).mul_const (f z)).sub_const
      (lineTest v g (q z) * f z)).pow 2

theorem test_varying (v : ℝ) (g : ℝ →ᵇ ℝ) (hq : Measurable q)
    (hi : MemLp f 2 μ) (hu : ∀ n, MemLp (u n) 2 μ)
    (hl : Tendsto (fun n => ∫ z, (u n z - f z)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, (gridTest n v g (q z) * u n z - lineTest v g (q z) * f z)^2 ∂μ)
      atTop (𝓝 0) := by
  have h := (hl.const_mul (2*‖g‖^2)).add ((test_fixed v g hq hi).const_mul 2)
  simp only [mul_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => integral_nonneg fun z => sq_nonneg _) (fun n => ?_)
  have hg {a : α → ℝ} (h : MemLp a 2 μ) := weight_L2 (grid_meas n v g) (grid_bound n v g) hq h
  have hh := weight_L2 (line_meas v g) (line_bound v g) hq hi
  have ha := ((hu n).sub hi).integrable_sq.const_mul (2*‖g‖^2)
  have hb := ((hg hi).sub hh).integrable_sq.const_mul 2
  rw [← integral_const_mul, ← integral_const_mul]
  erw [← integral_add ha hb]
  refine integral_mono (((hg (hu n)).sub hh).integrable_sq) (ha.add hb) ?_
  intro z
  simp only [Pi.sub_apply]
  have hk := pow_le_pow_left₀ (norm_nonneg _) (grid_bound n v g (q z)) 2
  rw [Real.norm_eq_abs, sq_abs] at hk
  nlinarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (u n z - f z)),
    sq_nonneg (gridTest n v g (q z) * (u n z - f z) -
      (gridTest n v g (q z) * f z - lineTest v g (q z) * f z))]

end Unified.Theory12
