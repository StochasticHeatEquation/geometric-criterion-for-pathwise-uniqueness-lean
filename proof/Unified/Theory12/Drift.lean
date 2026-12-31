import Unified.Theory12.Start
import Unified.Theory12.Terminal

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
  [IsProbabilityMeasure P] {ν : Measure α} [IsFiniteMeasure ν] {f : Ω × α → ℝ}

def average (ν : Measure α) (f : Ω × α → ℝ) (ω : Ω) := ∫ z, f (ω,z) ∂ν

theorem average_cauchy (hi : MemLp f 2 (P.prod ν)) :
    ∀ᵐ ω ∂P, average ν f ω ^ 2 ≤ ν.real Set.univ * ∫ z, f (ω,z) ^ 2 ∂ν := by
  filter_upwards [hi.integrable_sq.prod_right_ae, (hi.integrable one_le_two).prod_right_ae]
    with ω hω he
  exact finite_cauchy ((memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr hω)

theorem average_L2 (hi : MemLp f 2 (P.prod ν)) : MemLp (average ν f) 2 P := by
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable.integral_prod_right').mpr
  refine (hi.integrable_sq.integral_prod_left.const_mul (ν.real Set.univ)).mono'
    ((continuous_pow 2).comp_aestronglyMeasurable hi.aestronglyMeasurable.integral_prod_right') ?_
  filter_upwards [average_cauchy hi] with ω hω
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

def driftLp (hi : MemLp f 2 (P.prod ν)) := (average_L2 hi).toLp _

theorem average_bound (hi : MemLp f 2 (P.prod ν)) :
    ‖driftLp hi‖ ^ 2 ≤ ν.real Set.univ * ∫ z, f z ^ 2 ∂P.prod ν := by
  rw [lp_square, integral_prod _ hi.integrable_sq, ← integral_const_mul]
  refine integral_mono_ae (Lp.memLp (driftLp hi)).integrable_sq
    (hi.integrable_sq.integral_prod_left.const_mul _) ?_
  filter_upwards [average_cauchy hi, (average_L2 hi).coeFn_toLp] with ω hω he
  exact (congrArg (fun x : ℝ => x ^ 2) he).le.trans hω

theorem average_sub {g : Ω × α → ℝ} (hi : MemLp f 2 (P.prod ν)) (hg : MemLp g 2 (P.prod ν)) :
    driftLp hi - driftLp hg = driftLp (hi.sub hg) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (driftLp hi) (driftLp hg), (average_L2 hi).coeFn_toLp,
    (average_L2 hg).coeFn_toLp, (average_L2 (hi.sub hg)).coeFn_toLp,
    (hi.integrable one_le_two).prod_right_ae, (hg.integrable one_le_two).prod_right_ae]
    with ω hs hx hy hz hω hω'
  simp only [driftLp, Pi.sub_apply] at hs ⊢
  rw [hs, hx, hy, hz]
  exact (integral_sub hω hω').symm

theorem drift_limit {u : ℕ → Ω × α → ℝ}
    (hi : MemLp f 2 (P.prod ν)) (hu : ∀ n, MemLp (u n) 2 (P.prod ν))
    (hl : Tendsto (fun n => ∫ z, (u n z - f z)^2 ∂P.prod ν) atTop (𝓝 0)) :
    Tendsto (fun n => driftLp (hu n)) atTop (𝓝 (driftLp hi)) := by
  apply tendsto_sq_norm
  have h := hl.const_mul (ν.real Set.univ)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => sq_nonneg _) fun n => ?_
  rw [average_sub]
  exact average_bound ((hu n).sub hi)

theorem drift_terminal (v : ℝ) (g : ℝ →ᵇ ℝ) {q : Ω × α → ℝ × ℝ} (hq : Measurable q)
    {u : ℕ → Ω × α → ℝ}
    (hi : MemLp f 2 (P.prod ν)) (hu : ∀ n, MemLp (u n) 2 (P.prod ν))
    (hl : Tendsto (fun n => ∫ z, (u n z - f z)^2 ∂P.prod ν) atTop (𝓝 0)) :
    Tendsto (fun n => driftLp (weight_L2 (grid_meas n v g) (grid_bound n v g) hq (hu n)))
      atTop (𝓝 (driftLp (weight_L2 (line_meas v g) (line_bound v g) hq hi))) :=
  drift_limit _ _ (test_varying v g hq hi hu hl)

end Unified.Theory12
