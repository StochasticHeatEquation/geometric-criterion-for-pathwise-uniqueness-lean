import Unified.Local16.HeatOperator
import Mathlib.MeasureTheory.Function.Holder

open MeasureTheory Filter Set Topology SheTheorem Unified.Conv
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Local16.Volterra

variable {T : ℝ≥0} {k : ℝ}

theorem integrable_kernel (T : ℝ≥0) (p : Plane) (f : Space) :
    Integrable (fun q => kernel T p q * f q) volume := by
  by_cases h : 0 ≤ p.1 ∧ p.1 < (T:ℝ)
  · simp only [kernel,ite_eq_left h.2]
    exact (HeatContinuity.kernel_L2 h.1 p.2).integrable_mul (Lp.memLp f)
  have hz (q) : kernel T p q = 0 := by
    unfold kernel convolutionKernel
    split_ifs with ht hq
    · exact (h ⟨(hq.1.trans hq.2).le,ht⟩).elim
    all_goals rfl
  simp [hz]

def linear (hT : (T:ℝ) ≤ 1) : Space →ₗ[ℝ] Space where
  toFun f := (mem hT f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(mem hT (f+g)).coeFn_toLp,
      Lp.coeFn_add ((mem hT f).toLp _) ((mem hT g).toLp _),
      (mem hT f).coeFn_toLp,(mem hT g).coeFn_toLp] with p ha hb hf hg
    rw [ha,hb,Pi.add_apply,hf,hg,act,act,act,← integral_add
      (integrable_kernel T p f) (integrable_kernel T p g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with q hq
    rw [hq,Pi.add_apply,mul_add]
  map_smul' r f := by
    apply Lp.ext
    filter_upwards [(mem hT (r • f)).coeFn_toLp,
      Lp.coeFn_smul r ((mem hT f).toLp _),(mem hT f).coeFn_toLp] with p ha hb hf
    rw [RingHom.id_apply,ha,hb,Pi.smul_apply,hf,act,act,smul_eq_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul r f] with q hq
    rw [hq,Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem linear_le (hT : (T:ℝ) ≤ 1) (f : Space) : ‖linear hT f‖ ≤ 1 * ‖f‖ := by
  change ‖(mem hT f).toLp _‖ ≤ _
  rw [Lp.norm_toLp,one_mul,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (schur hT f)

def op (hT : (T:ℝ) ≤ 1) : Space →L[ℝ] Space :=
  (linear hT).mkContinuous 1 (linear_le hT)

theorem op_ae (hT : (T:ℝ) ≤ 1) (f : Space) :
    ⇑(op hT f) =ᵐ[volume] act T f := (mem hT f).coeFn_toLp

def factor (k : ℝ) (p : Plane) := Real.exp (-k * max 0 p.1)

theorem factor_mem (hk : 0 ≤ k) : MemLp (factor k) ∞ volume := by
  unfold factor
  apply memLp_top_of_bound (by fun_prop) 1
  filter_upwards with p
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (le_max_left _ _)

def discount (hk : 0 ≤ k) : Space →L[ℝ] Space :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL volume ∞ 2 2 ((factor_mem hk).toLp _)

theorem discount_ae (hk : 0 ≤ k) (f : Space) :
    ⇑(discount hk f) =ᵐ[volume] fun p => factor k p * f p := by
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2)
    ((factor_mem hk).toLp _) f).trans ?_
  filter_upwards [(factor_mem hk).coeFn_toLp] with p hp
  rw [hp]
  rfl

def transport (hT : (T:ℝ) ≤ 1) (hk : 0 ≤ k) : Space →L[ℝ] Space :=
  discount hk + k • ((op hT).comp (discount hk))

end Unified.Local16.Volterra
