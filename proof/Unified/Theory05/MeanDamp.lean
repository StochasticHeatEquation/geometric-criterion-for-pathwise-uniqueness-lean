import Unified.Theory05.ShiftControl
import Unified.MildGaussianBase
import Unified.MildDual
import Unified.MildDensity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Gaussian Unified.Mild
open scoped NNReal ENNReal BoundedContinuousFunction
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q P : Measure Ω} {F : Filtration ℝ≥0 m}
namespace Mean

def weight (a r : ℝ) := Real.exp (-a*r) * a

theorem damp {Y M : ℝ → ℝ} {c a T : ℝ} (ht : 0 ≤ T) (ha : 0 ≤ a)
    (hy : Continuous Y) (hm : Continuous M)
    (h : ∀ r ∈ Icc 0 T, Y r ≤ c + M r + a * ∫ x in Ioc 0 r, Y x) :
    Y T ≤ Real.exp (a*T) * (c + ∫ x in Ioc 0 T, weight a x * M x) + M T := by
  let G := fun r => c + a * ∫ x in (0:ℝ)..r, Y x
  let D := fun r => weight a r * (Y r - G r)
  have hg (r : ℝ) : HasDerivAt G (a * Y r) r :=
    ((intervalIntegral.integral_hasDerivAt_right (hy.intervalIntegrable _ _)
      hy.stronglyMeasurable.stronglyMeasurableAtFilter hy.continuousAt).const_mul a).const_add c
  have hd (r : ℝ) : HasDerivAt (fun u => Real.exp (-a*u) * G u) (D r) r := by
    convert (((hasDerivAt_id' r).const_mul (-a)).exp.mul (hg r)) using 1
    dsimp [D,weight]
    ring
  have hg' : Continuous G := continuous_iff_continuousAt.mpr fun r => (hg r).continuousAt
  have hc : Continuous D := by unfold D weight; fun_prop
  have he : (∫ r in Ioc 0 T, D r) = Real.exp (-a*T) * G T - c := by
    rw [← intervalIntegral.integral_of_le ht,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hd x) (hc.intervalIntegrable _ _)]
    simp [G]
  have hl : Real.exp (-a*T) * G T - c ≤ ∫ x in Ioc 0 T, weight a x * M x := by
    rw [← he]
    apply integral_mono_ae (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((show Continuous (fun x => weight a x * M x) by unfold weight; fun_prop).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le ha)
    have hh := h r ⟨hr.1.le,hr.2⟩
    dsimp [G]
    rw [intervalIntegral.integral_of_le hr.1.le]
    linarith
  have hG : G T ≤ Real.exp (a*T) * (c + ∫ x in Ioc 0 T, weight a x * M x) := by
    rw [neg_mul,Real.exp_neg,← div_eq_inv_mul] at hl
    exact (div_le_iff₀' (Real.exp_pos _)).mp (by linarith)
  have he' : Y T ≤ G T + M T := by
    dsimp [G]
    rw [intervalIntegral.integral_of_le ht]
    linarith [h T ⟨ht,le_rfl⟩]
  exact he'.trans (add_le_add_left hG _)

end Mean
end Theory05.Walsh.Shift
