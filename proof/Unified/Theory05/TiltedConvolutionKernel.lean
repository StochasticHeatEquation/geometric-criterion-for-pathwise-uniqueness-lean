import Unified.Local16.HeatTransport
import Unified.ConvMild

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Conv
open scoped NNReal ENNReal
namespace Convolution

open Unified.Local16

/-- Integral against a source point, with the spatial argument reflected
to match the causal Volterra kernel. -/
theorem atom_kernel (T : ℝ≥0) (q : ℝ × ℝ) (hq : 0 < q.1) :
    ⇑(atom T q.1.toNNReal q.2) =ᵐ[volume] fun p => Volterra.kernel T p q := by
  filter_upwards [atom_ae T q.1.toNNReal q.2] with p he
  rw [he,Real.coe_toNNReal _ hq.le,Volterra.kernel,convolutionKernel]
  by_cases ht : p.1 < (T:ℝ)
  · simp only [ht,hq,and_true,true_and,ite_true]
    rw [← neg_sub p.2 q.2,heatKernel_neg]
  simp [ht]

def source (T : ℝ≥0) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Space :=
  f q • atom T q.1.toNNReal q.2

theorem integral_op {T : ℝ≥0} (hT : (T:ℝ) ≤ 1) {f : ℝ × ℝ → ℝ}
    (hm : Measurable f) (hz : ∀ q, ¬ 0 < q.1 → f q = 0)
    (hl : MemLp f 2 volume) (hi : Integrable (source T f) volume) :
    (∫ q, source T f q) = Volterra.op hT (hl.toLp f) := by
  let R := fun z : (ℝ × ℝ) × (ℝ × ℝ) => Volterra.kernel T z.2 z.1 * f z.1
  have hr : Measurable R :=
    ((Volterra.meas T).comp (measurable_snd.prodMk measurable_fst)).mul (hm.comp measurable_fst)
  have he (q) : (fun p => R (q,p)) =ᵐ[volume] source T f q := by
    by_cases h : 0 < q.1
    · filter_upwards [Lp.coeFn_smul (f q) (atom T q.1.toNNReal q.2),atom_kernel T q h] with p h₁ h₂
      simp only [source,h₁,Pi.smul_apply,h₂,R,smul_eq_mul,mul_comm]
    simp [source,hz q h,R]
    exact (Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))).symm
  apply Lp.ext
  refine (Parametric.integral_ae hi hr he).symm.trans (EventuallyEq.trans ?_
    (Volterra.op_ae hT (hl.toLp f)).symm)
  exact ae_of_all _ fun p => integral_congr_ae
    (hl.coeFn_toLp.mono fun q hq => congrArg (Volterra.kernel T p q * ·) hq.symm)

end Convolution
end Theory05.Walsh.Shift
