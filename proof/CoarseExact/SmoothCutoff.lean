import Unified.Local16.TimeCut

open Real Filter Set Unified.Clock
open scoped Topology ContDiff
noncomputable section
namespace Unified.Laplace30.Coarse.Smooth
set_option maxHeartbeats 1400000

theorem cutoff_first_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℕ) (x : ℝ), ‖deriv (test R) x‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := bump.hasCompactSupport.exists_bound_iteratedFDeriv bump.contDiff 1
  refine ⟨B,hB,fun R x => ?_⟩
  let k := ((R : ℝ)+1)⁻¹
  have hk : 0 < k := by unfold k; positivity
  have he : ‖deriv bump (k*x)‖ ≤ B := by
    have hh := hb 1 le_rfl (k*x)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, show 1 = 0+1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero] at hh
    exact hh
  rw [show deriv (test R) x = k * deriv bump (k*x) from deriv_comp_mul_left k bump x,
    norm_mul, Real.norm_of_nonneg hk.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (by simp : (1 : ℝ) ≤ R+1))).trans he

theorem cutoff_uniform : ∃ B : ℝ, 1 ≤ B ∧ ∀ n y,
    ‖test n y‖ ≤ 1 ∧ ‖deriv (test n) y‖ ≤ B ∧ ‖deriv (deriv (test n)) y‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := cutoff_first_bound
  obtain ⟨D,hD,hd⟩ := test_second_bound
  refine ⟨1+B+D,by linarith,fun n y => ⟨?_,?_,?_⟩⟩
  · rw [Real.norm_of_nonneg (test_nonneg n y)]
    exact bump.le_one
  · exact (hb n y).trans (by linarith)
  · exact ((hd n y).trans (div_le_self hD (one_le_pow₀ (by simp)))).trans (by linarith)

theorem cutoff_eventual (y : ℝ) :
    ∀ᶠ n : ℕ in atTop, test n y = 1 ∧ deriv (test n) y = 0 ∧
      deriv (deriv (test n)) y = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt |y|
  filter_upwards [eventually_ge_atTop N] with n hn
  have he : test n =ᶠ[𝓝 y] fun _ => (1:ℝ) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hN)] with z hz
    exact test_core (hz.le.trans (Nat.cast_le.mpr hn))
  exact ⟨he.eq_of_nhds,by simpa using he.deriv.eq_of_nhds,by simpa using he.deriv.deriv.eq_of_nhds⟩

end Unified.Laplace30.Coarse.Smooth
#print axioms Unified.Laplace30.Coarse.Smooth.cutoff_uniform
#print axioms Unified.Laplace30.Coarse.Smooth.cutoff_eventual
