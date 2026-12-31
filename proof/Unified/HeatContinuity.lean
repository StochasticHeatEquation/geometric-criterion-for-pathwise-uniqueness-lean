import SheTheorem.ConvolutionEnergy

noncomputable section
open MeasureTheory Filter SheTheorem Real
open scoped Topology
namespace Unified.HeatContinuity

def potential (f : ℝ × ℝ → ℝ) (t x : ℝ) :=
  ∫ p, convolutionKernel t x p * f p

variable {f : ℝ × ℝ → ℝ} {s t : ℝ}

theorem kernel_L2 (ht : 0 ≤ t) (x : ℝ) : MemLp (convolutionKernel t x) 2 volume :=
  (memLp_two_iff_integrable_sq (measurable_convolutionKernel t x).aestronglyMeasurable).2
    (integrable_sq_convolutionKernel ht x)

theorem increment (hf : MemLp f 2 volume) (ht : 0 ≤ t) (hs : 0 ≤ s) (x y : ℝ) :
    dist (potential f t x) (potential f s y) ≤
      √(∫ p, (convolutionKernel t x p - convolutionKernel s y p)^2) * √(∫ p, f p ^ 2) := by
  have hK := (memLp_two_iff_integrable_sq
    ((measurable_convolutionKernel t x).sub (measurable_convolutionKernel s y)).aestronglyMeasurable).2
      (integrable_sq_sub_convolutionKernel hs ht x y)
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := fun p => convolutionKernel t x p - convolutionKernel s y p)
    (g := f) (μ := volume) (by simpa [Pi.sub_def] using hK) (by simpa using hf)
  have hi (r w : ℝ) (hr : 0 ≤ r) : Integrable (fun p => convolutionKernel r w p * f p) volume :=
    (kernel_L2 hr w).integrable_mul hf
  rw [dist_eq_norm, potential, potential,
    ← integral_sub (hi t x ht) (hi s y hs)]
  simp only [← sub_mul]
  apply (norm_integral_le_integral_norm _).trans
  simpa only [norm_mul, Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using h

theorem time_bound (hs : 0 ≤ s) (ht : 0 ≤ t) (x : ℝ) :
    (∫ p, (convolutionKernel t x p - convolutionKernel s x p)^2) ≤
      2 * √(|t-s| / 2) / √π := by
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact integral_sq_sub_convolutionKernel_time_le hs h x
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    have he (p : ℝ × ℝ) : (convolutionKernel s x p - convolutionKernel t x p)^2 =
        (convolutionKernel t x p - convolutionKernel s x p)^2 := by ring
    simpa only [he] using
      integral_sq_sub_convolutionKernel_time_le ht h x

/-- Joint continuity of the deterministic heat potential for arbitrary L² forcing. -/
theorem continuousAt_potential (hf : MemLp f 2 volume) (ht : 0 < t) (x : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ => potential f q.1 q.2) (t,x) := by
  let N := √(∫ p, f p ^ 2)
  let U := fun q : ℝ × ℝ => √(2 * √(|q.1-t| / 2) / √π) * N +
      √(∫ p, (convolutionKernel t q.2 p - convolutionKernel t x p)^2) * N
  have hU : Continuous U := by
    have h := (continuous_integral_sq_sub_convolutionKernel_space ht.le x).comp
      (continuous_snd (X := ℝ) (Y := ℝ))
    have h₁ : Continuous (fun q : ℝ × ℝ => √(2 * √(|q.1-t| / 2) / √π) * N) := by fun_prop
    exact h₁.add (h.sqrt.mul continuous_const)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := U) ?_ ?_
  · filter_upwards [(continuous_fst.tendsto (t,x)).eventually (lt_mem_nhds ht)] with q hq
    rw [← dist_eq_norm]
    apply (dist_triangle _ (potential f t q.2) _).trans
    exact add_le_add ((increment hf hq.le ht.le q.2 q.2).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (time_bound ht.le hq.le q.2))
        (Real.sqrt_nonneg _))) (increment hf ht.le ht.le q.2 x)
  · simpa [U] using hU.tendsto (t,x)

end Unified.HeatContinuity
