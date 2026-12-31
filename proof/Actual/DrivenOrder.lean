import Actual.Construction
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Driven
variable {p : Scheme} {h u v : Profile} {t r : ℝ}
open Stable ProbabilityTheory
variable {M : Tape} {μ ν : FiniteMeasure ℝ} {d : ℝ}

/-- For ordered data, the difference of the free terms is excessive.
The damped correction can never exceed that difference. -/
theorem correction_order (p : Scheme) (hu : Measurable (Function.uncurry u))
    (hv : Measurable (Function.uncurry v)) (he : Excessive (v-u)) (n : ℕ)
    (ht : 0 < t) (x : ℝ) :
    q p v n t x - q p u n t x ≤ (v-u) t x := by
  induction n generalizing t x with
  | zero => simpa [q] using he.pos t ht x
  | succ n ih =>
    have h₁ := source_strip hu (q_good p hu n)
    have h₂ := source_strip hv (q_good p hv n)
    have hi : IntegrableOn (fun r => Real.exp (-p.C*(t-r)) * (p.C * (v-u) t x)) (Ioo 0 t) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
    rw [q,q,damp,damp,← integral_sub (h₂.weighted p.Cpos.le t x) (h₁.weighted p.Cpos.le t x)]
    refine (integral_mono_ae ((h₂.weighted p.Cpos.le t x).sub
      (h₁.weighted p.Cpos.le t x)) hi ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      simp only [Pi.sub_apply]
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (he.le t r hr x) p.Cpos.le)
      unfold smoothed
      rw [← integral_sub (h₂.space t x r hr) (h₁.space t x r hr),← integral_const_mul]
      refine integral_mono ((h₂.space t x r hr).sub (h₁.space t x r hr))
        ((he.space t r hr x).const_mul _) ?_
      intro y
      dsimp only [Pi.sub_apply]
      rw [← mul_sub,mul_left_comm p.C]
      apply mul_le_mul_of_nonneg_left _ (heatKernel_nonneg _ _)
      have h := ih hr.1 y
      simp only [Pi.sub_apply] at h
      have hg := gain_le p (x:=y)
        (show u r y - q p u n r y ≤ v r y - q p v n r y from by linarith)
      unfold src react
      linarith
    · have hi' := damp_affine_integral p.C ((v-u) t x) 0 ht
      simp only [zero_mul,add_zero] at hi'
      exact hi'.trans_le (sub_le_self _ (mul_nonneg (Real.exp_pos _).le (he.pos _ ht x)))

theorem solve_order (p : Scheme) (hu : Measurable (Function.uncurry u))
    (hv : Measurable (Function.uncurry v)) (he : Excessive (v-u))
    (ht : 0 < t) (x : ℝ) : solve p u t x ≤ solve p v t x := by
  have h := le_of_tendsto' ((q_lim p hv ht x).sub (q_lim p hu ht x))
    (fun n => correction_order p hu hv he n ht x)
  simp only [Pi.sub_apply] at h
  unfold solve
  linarith

end SHEClosed.Actual.Driven
