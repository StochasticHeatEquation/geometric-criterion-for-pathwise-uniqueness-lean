import Unified.Theory07.Matching
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
namespace Unified.Theory07
variable {a ℓ s : ℝ} {h : ℝ → ℝ}

theorem exp_integral (ha : 0 < a) : (∫ x, expKernel a x) = 2/a := by
  have hL : EqOn (expKernel a) (fun x => exp (a*x)) (Iic 0) := by
    intro x hx
    simp [expKernel, abs_of_nonpos (show x ≤ 0 from hx)]
  have hR : EqOn (expKernel a) (fun x => exp (-a*x)) (Ioi 0) := by
    intro x hx
    simp [expKernel, abs_of_pos (show 0 < x from hx)]
  have iL := (integrableOn_exp_mul_Iic ha 0).congr_fun hL.symm measurableSet_Iic
  have iR := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun hR.symm measurableSet_Ioi
  have hi := iL.union iR
  rw [Iic_union_Ioi, integrableOn_univ] at hi
  rw [← integral_add_compl (measurableSet_Iic (a := (0:ℝ))) hi, compl_Iic,
    setIntegral_congr_fun measurableSet_Iic hL, setIntegral_congr_fun measurableSet_Ioi hR,
    integral_exp_mul_Iic ha, integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp only [mul_zero, exp_zero]
  ring

theorem kernel_mass (hl : 0 < ℓ) (x : ℝ) : (∫ y, kernel ℓ x y) = 2/ℓ :=
  (integral_sub_left_eq_self (expKernel ℓ) volume x).trans (exp_integral hl)

theorem kernel_L1 (hl : 0 < ℓ) (x : ℝ) : Integrable (kernel ℓ x) := by
  by_contra hn
  have hz := kernel_mass hl x
  rw [integral_undef hn] at hz
  exact (show 0 < 2/ℓ by positivity).ne hz

def laplace (a x : ℝ) := a/2 * expKernel a x

theorem laplace_pos (ha : 0 < a) (x : ℝ) : 0 < laplace a x :=
  mul_pos (half_pos ha) (exp_pos _)

theorem laplace_density (ha : 0 < a) : Density (laplace a) := by
  have hm : (∫ x, laplace a x) = 1 := by
    unfold laplace
    rw [integral_const_mul, exp_integral ha]
    field_simp
  have hi : Integrable (laplace a) := by
    by_contra hn
    rw [integral_undef hn] at hm
    exact zero_ne_one hm
  refine ⟨Eventually.of_forall fun x => (laplace_pos ha x).le,hi,hm,?_⟩
  apply hi.bdd_mul hi.aestronglyMeasurable (c := a/2)
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_pos (laplace_pos ha x), laplace, expKernel]
  exact mul_le_of_le_one_right (half_pos ha).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _)))

theorem laplace_minorant (hl : 0 < ℓ) (ha : 0 < a) (x : ℝ) :
    2/(ℓ+a) * laplace a x ≤ potential ℓ (laplace a) x := by
  rw [← kernel_mass (add_pos hl ha) x, ← integral_mul_const]
  refine integral_mono ((kernel_L1 (add_pos hl ha) x).mul_const _)
    (kernel_integrable hl (laplace_density ha) x) fun y => ?_
  have h : |y| ≤ |x-y| + |x| := by
    simpa [abs_sub_comm y x] using abs_add_le (y-x) x
  dsimp only [kernel, laplace, expKernel]
  rw [mul_left_comm _ (a/2), mul_left_comm (exp _) (a/2), ← exp_add, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (half_pos ha).le
  rw [exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left h ha.le]

theorem strict_test (hl : 0 < ℓ) (hs : 0 < s) (hu : s < 2/ℓ) :
    ∃ h, Density h ∧ 0 < energy ℓ s h := by
  have hx : 0 < 2/s - ℓ := sub_pos.mpr ((lt_div_iff₀ hs).mpr
    (by linarith [(lt_div_iff₀ hl).mp hu]))
  obtain ⟨a, ha, hsmall⟩ := exists_between hx
  have ht : s < 2/(ℓ+a) := (lt_div_iff₀ (add_pos hl ha)).mpr
    (by linarith [(lt_div_iff₀ hs).mp (show ℓ+a < 2/s by linarith)])
  have hh := laplace_density ha
  refine ⟨_,hh,?_⟩
  have hp : 0 < ∫ x, laplace a x * laplace a x := by
    apply lt_of_le_of_ne (integral_nonneg fun x => mul_self_nonneg _)
    intro hz
    have he := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => mul_self_nonneg _) hh.square).mp hz.symm
    obtain ⟨x,heq⟩ := he.exists
    exact (mul_pos (laplace_pos ha x) (laplace_pos ha x)).ne' heq
  apply sub_pos.mpr
  refine (mul_lt_mul_of_pos_right ht hp).trans_le ?_
  rw [← integral_const_mul]
  refine integral_mono (hh.square.const_mul _)
    (hh.integrable.mul_bdd (potential_meas ℓ hh) (Eventually.of_forall (potential_norm hl hh))) ?_
  intro x
  dsimp only
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (laplace_minorant hl ha x) (laplace_pos ha x).le

#print axioms exp_integral
#print axioms kernel_mass
#print axioms kernel_L1
#print axioms laplace_pos
#print axioms laplace_density
#print axioms laplace_minorant
#print axioms strict_test
#check strict_test
end Unified.Theory07
