import Unified.Local19.Majorant
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.KernelSeriesProof

def kernelArg (τ : ℂ) (s : ℝ) : ℂ := Complex.exp ((-(s:ℂ))*τ)
def kernel (τ q : ℂ) (s : ℝ) : ℂ := Complex.exp (-q * Complex.log (1-kernelArg τ s))-1
def majorant (a ρ s : ℝ) : ℝ := (1-Real.exp (-a*s)) ^ (-ρ) - 1

theorem kernelArg_norm (τ : ℂ) (s : ℝ) : ‖kernelArg τ s‖ = Real.exp (-τ.re*s) := by
  rw [kernelArg,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.neg_re,Complex.neg_im]
  ring

theorem kernelArg_lt {τ : ℂ} (hτ : 0 < τ.re) {s : ℝ} (hs : 0 < s) : ‖kernelArg τ s‖ < 1 := by
  rw [kernelArg_norm,Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hτ) hs

theorem kernel_series {τ : ℂ} (hτ : 0 < τ.re) (q : ℂ) {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℕ => Ring.choose (q + ↑(n+1) - 1) (n+1) * kernelArg τ s ^ (n+1))
      (kernel τ q s) := by
  let z := kernelArg τ s
  have hz : ‖z‖ < 1 := kernelArg_lt hτ hs
  have hball : z ∈ Metric.eball (0:ℂ) (1:ℝ≥0∞) := by
    rw [Metric.mem_eball,edist_zero_right]
    rw [← ofReal_norm,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1) |>.mpr hz
  have hh := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero q).hasSum hball
  simp only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,zero_add] at hh
  have hZ : 1-z ≠ 0 := by
    intro h
    have h1 : z = 1 := (sub_eq_zero.mp h).symm
    rw [h1,norm_one] at hz
    exact (lt_irrefl _) hz
  have he : 1/(1-z)^q = Complex.exp (-q * Complex.log (1-z)) := by
    rw [one_div,← Complex.cpow_neg,Complex.cpow_def,if_neg hZ]
    congr 1
    ring
  rw [he] at hh
  have ht := hh.summable.tsum_eq_zero_add
  rw [hh.tsum_eq] at ht
  simp only [Ring.choose_zero_right,pow_zero,mul_one] at ht
  have htail : Summable (fun n : ℕ => Ring.choose (q+↑(n+1)-1) (n+1)*z^(n+1)) :=
    (summable_nat_add_iff 1).mpr hh.summable
  have hEq : (∑' n : ℕ, Ring.choose (q+↑(n+1)-1) (n+1)*z^(n+1)) = kernel τ q s := by
    unfold kernel
    exact (eq_sub_iff_add_eq).mpr (by rw [add_comm]; exact ht.symm)
  rw [← hEq]
  exact htail.hasSum

theorem kernel_majorant {τ : ℂ} (hτ : 0 < τ.re) (q : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖kernel τ q s‖ ≤ majorant τ.re ‖q‖ s := by
  let r := Real.exp (-τ.re*s)
  have hr : r < 1 := by unfold r; rw [← kernelArg_norm]; exact kernelArg_lt hτ hs
  have hpos : 0 < 1-r := sub_pos.mpr hr
  have hl := Unified.Local19.log_sub_majorant (u:=kernelArg τ s) (r:=r) (kernelArg_norm τ s).le hr
  unfold kernel majorant
  refine (Unified.Local19.exp_sub_majorant _).trans ?_
  rw [norm_mul,norm_neg,Real.rpow_def_of_pos hpos]
  have hlog := mul_le_mul_of_nonneg_left hl (norm_nonneg q)
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  exact hlog.trans_eq (by ring)

end Unified.KernelSeriesProof
#print axioms Unified.KernelSeriesProof.kernel_series
#print axioms Unified.KernelSeriesProof.kernel_majorant
