import Unified.Local17.WindowBridge
import Unified.Local17.FixedTailWindow
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set SheTheorem Unified Unified.Local17
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.OrdinaryWindowSpectral
set_option maxHeartbeats 1000000

/-- A root limit gives any strictly weaker exponential upper rate, with a
single finite constant absorbing the finitely many early indices. -/
theorem root_limit_uniform_upper {w : ℕ→ℝ} {r R : ℝ} (hw : ∀ n, 0≤w n)
    (hR : 0<R) (hrR : r<R) (hr : Tendsto (fun n => (w n)^((n:ℝ)⁻¹)) atTop (𝓝 r)) :
    ∃ B : ℝ, 1≤B ∧ ∀ n, w n≤B*R^n := by
  have he : ∀ᶠ n in atTop, (w n)^((n:ℝ)⁻¹)<R := hr.eventually (Iio_mem_nhds hrR)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let B := 1+∑ n∈Finset.range (N+1), w n/R^n
  have hB : 1≤B := by
    dsimp [B]
    linarith [Finset.sum_nonneg (s:=Finset.range (N+1)) (fun n _ => div_nonneg (hw n) (pow_pos hR n).le)]
  refine ⟨B,hB,?_⟩
  intro n
  by_cases hn : n<N+1
  · have hsingle : w n/R^n ≤ ∑ m∈Finset.range (N+1), w m/R^m :=
      Finset.single_le_sum (fun m _ => div_nonneg (hw m) (pow_pos hR m).le) (Finset.mem_range.mpr hn)
    apply (div_le_iff₀ (pow_pos hR n)).mp
    linarith [hsingle]
  · have hn1 : 0<n := lt_of_lt_of_le (Nat.zero_lt_succ N) (le_of_not_gt hn)
    have hsmall := (hN n (by omega)).le
    have hpow : w n≤R^n := by
      calc
        w n = ((w n)^((n:ℝ)⁻¹))^(n:ℝ) := by
          rw [← Real.rpow_mul (hw n),inv_mul_cancel₀ (by exact_mod_cast hn1.ne'),Real.rpow_one]
        _ ≤ R^(n:ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg (hw n) _) hsmall (by positivity)
        _ = R^n := Real.rpow_natCast _ _
    exact hpow.trans (by simpa using mul_le_mul_of_nonneg_right hB (pow_nonneg hR.le n))

end Unified.DotTakeover.OrdinaryWindowSpectral
#print axioms Unified.DotTakeover.OrdinaryWindowSpectral.root_limit_uniform_upper

