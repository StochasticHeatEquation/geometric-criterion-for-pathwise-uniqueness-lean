import Unified.Theory02.Reproducing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace
namespace Unified.Theory02

def tailFn (l x : ℝ) := (Ioi x).indicator (fun u : ℝ => exp (-l*u))

variable {l : ℝ}

theorem tail_prod (l x y : ℝ) :
    (fun u => tailFn l x u * tailFn l y u) =
      (Ioi (max x y)).indicator (fun u => exp (-(2*l)*u)) := by
  funext u
  simp only [tailFn, indicator, mem_Ioi, max_lt_iff]
  by_cases hx : x < u <;> by_cases hy : y < u <;> simp [hx, hy]
  rw [← exp_add]
  congr 1
  ring

theorem tail_mem (hl : 0 < l) (x : ℝ) : MemLp (tailFn l x) 2 (volume : Measure ℝ) := by
  have h : Continuous (fun u : ℝ => exp (-l*u)) := by fun_prop
  apply (memLp_two_iff_integrable_sq
    (h.measurable.indicator measurableSet_Ioi).aestronglyMeasurable).mpr
  change Integrable (fun u => tailFn l x u ^ 2)
  simp only [sq]
  rw [tail_prod, max_self]
  exact (integrableOn_exp_mul_Ioi (by linarith : -(2*l) < 0) x).integrable_indicator
    measurableSet_Ioi

def tailVec (hl : 0 < l) (x : ℝ) : Lsq := (tail_mem hl x).toLp (tailFn l x)
def feature (hl : 0 < l) (x : ℝ) : Lsq := (√(2*l)*exp (l*x)) • tailVec hl x

theorem tail_inner (hl : 0 < l) (x y : ℝ) :
    ⟪tailVec hl x,tailVec hl y⟫_ℝ = exp (-(2*l)*max x y)/(2*l) := by
  rw [L2.inner_def]
  calc
    _ = ∫ u, tailFn l x u * tailFn l y u := by
      apply integral_congr_ae
      filter_upwards [(tail_mem hl x).coeFn_toLp, (tail_mem hl y).coeFn_toLp] with u hx hy
      unfold tailVec
      rw [hx, hy, Real.inner_apply, mul_comm]
    _ = _ := by
      rw [tail_prod, integral_indicator measurableSet_Ioi,
        integral_exp_mul_Ioi (by linarith : -(2*l) < 0), neg_div_neg_eq]

theorem feature_inner (hl : 0 < l) (x y : ℝ) :
    ⟪feature hl x,feature hl y⟫_ℝ = exp (-l * |x-y|) := by
  rw [feature, feature, real_inner_smul_left, real_inner_smul_right, tail_inner]
  calc
    _ = (√(2*l))^2/(2*l) * (exp (l*x) * exp (l*y) * exp (-(2*l)*max x y)) := by ring
    _ = _ := by
      rw [Real.sq_sqrt (by positivity), div_self (by positivity), one_mul, ← exp_add, ← exp_add]
      congr 1
      rcases le_total x y with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring

#print axioms feature_inner
end Unified.Theory02
