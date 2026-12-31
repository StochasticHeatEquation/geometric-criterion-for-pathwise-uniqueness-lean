import Unified.Local17.OrderedGate
import Mathlib.MeasureTheory.Measure.CompleteLattice

/-! Compare the two arbitrary starting measures with their supremum.
The constant 4 is independent of the measures, including the zero state. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem wide_sum {x y z : FM} (h : (x : Measure ℝ) ≤ (y : Measure ℝ) + (z : Measure ℝ)) :
    moment x 128 ≤ moment y 128 + moment z 128 := by
  have p : (0:ℝ) < 128 := by norm_num
  have e := integral_mono_measure h (ae_of_all _ fun _ => heatKernel_nonneg 128 _)
    ((moment_int y p).add_measure (moment_int z p))
  rw [integral_add_measure (moment_int _ p) (moment_int _ p)] at e
  exact e

theorem charge_symm (x y : FM) : charge x y = charge y x := by
  unfold charge loadPair gap
  rw [variation_symm x y,add_right_comm (1:ℝ)]

theorem charge_upper {x y z : FM} (h : (z : Measure ℝ) = (x : Measure ℝ) ⊔ (y : Measure ℝ)) :
    charge z y ≤ 2 * charge x y := by
  have zy : (y : Measure ℝ) ≤ (z : Measure ℝ) := by rw [h]; exact le_sup_right
  have sum : (z : Measure ℝ) ≤ (x : Measure ℝ) + (y : Measure ℝ) := by
    rw [h]
    exact sup_le (fun _ => le_self_add) (fun _ => le_add_self)
  have sub : (z : Measure ℝ) ≤ (variation x y : Measure ℝ) + (y : Measure ℝ) := by
    rw [h]
    exact sup_le (le_variation_add x y) (fun _ => le_add_self)
  have dg : gap z y ≤ gap x y := by
    unfold gap
    rw [ordered_variation zy (by norm_num : (0:ℝ) < 128)]
    exact sub_le_iff_le_add.mpr (wide_sum sub)
  have hg : loadPair z y ≤ 4 * loadPair x y := by
    unfold loadPair
    linarith [wide_sum sum,tail_nonneg x 128,tail_nonneg y 128]
  have sq : loadPair z y ^ (1/2:ℝ) ≤ 2 * loadPair x y ^ (1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
    have q := Real.sqrt_le_sqrt hg
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]] at q
    exact q
  unfold charge
  rw [← mul_assoc]
  exact mul_le_mul sq (Real.rpow_le_rpow (tail_nonneg _ _) dg (by norm_num))
    (Real.rpow_nonneg (tail_nonneg _ _) _) (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (zero_le_one.trans (load_one _ _)) _))

theorem charge_nonneg (x y : FM) : 0 ≤ charge x y :=
  mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (load_one _ _)) _)
    (Real.rpow_nonneg (tail_nonneg _ _) _)

theorem unordered {g : FM → ℝ} {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ x y : FM, (y : Measure ℝ) ≤ (x : Measure ℝ) → x ≠ y →
      |g x - g y| ≤ L * charge x y) (x y : FM) :
    |g x - g y| ≤ 4*L * charge x y := by
  have fin : IsFiniteMeasure ((x : Measure ℝ) ⊔ (y : Measure ℝ)) := by
    have h' : (x : Measure ℝ) ⊔ (y : Measure ℝ) ≤ (x : Measure ℝ) + (y : Measure ℝ) :=
      sup_le (fun _ => le_self_add) (fun _ => le_add_self)
    exact ⟨(h' univ).trans_lt (measure_lt_top _ _)⟩
  let z : FM := ⟨(x : Measure ℝ) ⊔ (y : Measure ℝ),fin⟩
  have est (u v : FM) (e : (z : Measure ℝ) = (u : Measure ℝ) ⊔ (v : Measure ℝ)) :
      |g z - g v| ≤ L * (2 * charge u v) := by
    by_cases a : z = v
    · rw [a,sub_self,abs_zero]
      exact mul_nonneg hl (mul_nonneg (by norm_num) (charge_nonneg _ _))
    exact (h z v (by rw [e]; exact le_sup_right) a).trans (mul_le_mul_of_nonneg_left (charge_upper e) hl)
  have a := est x y rfl
  have b := est y x (sup_comm _ _)
  rw [charge_symm y x,abs_sub_comm] at b
  exact (abs_sub_le (g x) (g z) (g y)).trans ((add_le_add b a).trans_eq (by ring))

end Unified.Local17.Physical

#check Unified.Local17.Physical.wide_sum
#print axioms Unified.Local17.Physical.wide_sum
#check Unified.Local17.Physical.charge_symm
#print axioms Unified.Local17.Physical.charge_symm
#check Unified.Local17.Physical.charge_upper
#print axioms Unified.Local17.Physical.charge_upper
#check Unified.Local17.Physical.charge_nonneg
#print axioms Unified.Local17.Physical.charge_nonneg
#check Unified.Local17.Physical.unordered
#print axioms Unified.Local17.Physical.unordered
