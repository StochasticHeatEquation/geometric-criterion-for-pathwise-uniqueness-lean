import Unified.Local16.MassHeatExpect

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {S : Set ℝ} {R q m₀ : ℝ}

variable {H : Ω → ℝ≥0 → ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}

theorem half_shift (hd : 16 ≤ d) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (x : ℝ) :
    heatKernel (d/2+t) x ≤ 2 * heatKernel d x := by
  have hr : 0 < d/2+t := by linarith
  have hp : 0 < d := by linarith
  rw [heatKernel,heatKernel,ite_eq_left hr,ite_eq_left hp,← mul_assoc]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm _ (2:ℝ)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ 4*(d/2+t)-d by linarith)]
  · apply Real.exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

theorem half_convolution (hd : 16 ≤ d) {t : ℝ} (ht : 0 < t) (ht' : t < 1) (x : ℝ) :
    (∫ y, heatKernel t (x-y) * heatKernel (d/2) y) ≤ 2 * heatKernel d x := by
  have he := integral_heatKernel_mul_heatKernel ht (by linarith : 0 < d/2) x 0
  simp only [sub_zero,add_comm t] at he
  exact he.trans_le (half_shift hd ht.le ht' x)

theorem JumpTilt.half_mean [F.IsRightContinuous] (j : JumpTilt c D μ X u l I Z Q)
    (sol : LocalSolution D c.γ μ X u) (hd : 16 ≤ d) (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ)
    (hm : pair μ (heatKernel d) ≤ m₀) :
    let Y := fun ω => pair (X T ω) (heatKernel (d/2))
    Integrable Y (Q T) ∧ (∫ ω, Y ω ∂Q T) ≤ Real.exp (supA c.A) * (2 * m₀) := by
  have hv : 0 ≤ (T:ℝ) := T.val_nonneg
  have he := j.heat_expect sol (by linarith : 16 ≤ d+2*T) hT hδ
  rw [show (d + 2*(T:ℝ))/2 = d/2+T by ring,add_sub_cancel_right] at he
  refine ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_left hm (by norm_num))) (Real.exp_pos _).le)⟩
  have hi (r : ℝ) (hr : 0 < r) : Integrable (heatKernel r) μ.toMeasure := by
    simpa only [zero_sub,heatKernel_neg] using HeatStart.slice_integrable μ hr 0
  unfold pair
  rw [← integral_const_mul]
  exact integral_mono (hi _ (by linarith)) ((hi d (by linarith)).const_mul 2)
    (half_shift hd hv hT)

def massThreshold (A : ℝ → ℝ) (m₀ : ℝ) := 8 * (1+m₀) * Real.exp (supA A)

theorem JumpTilt.mass_fail [F.IsRightContinuous] (j : JumpTilt c D μ X u l I Z Q)
    (sol : LocalSolution D c.γ μ X u) (hd : 16 ≤ d) (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ)
    (hm : pair μ (heatKernel d) ≤ m₀) :
    (Q T).real {ω | massThreshold c.A m₀ < pair (X T ω) (heatKernel (d/2))} ≤ 1/4 := by
  let Y := fun ω => pair (X T ω) (heatKernel (d/2))
  let M := massThreshold c.A m₀
  have hn : 0 ≤ m₀ := le_trans (integral_nonneg (heatKernel_nonneg d)) hm
  have hp : 0 < M := by unfold M massThreshold; positivity
  obtain ⟨hi,he⟩ := j.half_mean sol hd hT hδ hm
  have hY : 0 ≤ᵐ[Q T] Y := ae_of_all _ fun ω => integral_nonneg (heatKernel_nonneg _)
  have : IsProbabilityMeasure (Q T) := j.probability T
  have hh := mul_meas_ge_le_integral_of_nonneg hY hi M
  apply le_trans (measureReal_mono (μ := Q T) (show {ω | M < Y ω} ⊆ {ω | M ≤ Y ω} from fun ω h => (show M < Y ω from h).le))
  apply le_of_mul_le_mul_left _ hp
  refine hh.trans (he.trans ?_)
  unfold M massThreshold
  nlinarith [Real.exp_pos (supA c.A)]

end Unified.Local16.Control
