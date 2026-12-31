import Unified.Local17.Driver26

/-! Interface to CriticalGeometry.descentOrder at h=1, x=0.
Only large initial heat mass needs the power-32 probability estimate.
The small-mass bound follows from the Markov property. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem descent_input {K : Law} [∀ t, IsMarkovKernel (K t)] {b A : ℝ} (ha : 0 ≤ A)
    (μ : State) (ini : unitState K μ.val)
    (descent : 1 ≤ Z μ → down K b μ.val ≤ A * ((1+Z μ)/2)^(-32:ℝ)) :
    driverStart K b ((1+A)*2^32) μ.val := by
  refine ⟨ini,?_⟩
  change (1+Z μ)^26 * down K b μ.val ≤ _
  have z := zp μ
  have h : 1 ≤ 1+Z μ := le_add_of_nonneg_right z.le
  have p : 0 ≤ down K b μ.val := measureReal_nonneg
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (by norm_num : 26 ≤ 32)) p).trans ?_
  rcases le_total (Z μ) 1 with q|q
  · have hi : down K b μ.val ≤ 1 := by
      unfold down
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    exact (mul_le_of_le_one_right (by positivity) hi).trans
      ((pow_le_pow_left₀ (by positivity) (by linarith : 1+Z μ ≤ 2) _).trans
        (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right ha)))
  refine (mul_le_mul_of_nonneg_left (descent q) (by positivity)).trans ?_
  rw [Real.rpow_neg (by positivity : 0 ≤ (1+Z μ)/2),
    show (32:ℝ) = ((32:ℕ):ℝ) by norm_num,Real.rpow_natCast,div_pow]
  have e : (1+Z μ)^32 * (A * (((1+Z μ)^32 / 2^32)⁻¹)) = A*2^32 := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end Unified.Local17.Physical

#check Unified.Local17.Physical.descent_input
#print axioms Unified.Local17.Physical.descent_input
