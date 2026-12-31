import Unified.Local16.ExpJet

open MeasureTheory Set Filter Topology Unified.Stable Unified.Local16.WeakTime SheTheorem
open scoped NNReal ContDiff
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {c : Control a} {T : ℝ≥0} {d b L : ℝ} {g : ℝ → ℝ}

def jetCost (K L b : ℝ) := Real.exp K*b +
  (Real.exp K*L*b + Real.exp K*b) +
  (((Real.exp K*L*L + Real.exp K*L)*b + Real.exp K*L*b) +
    (Real.exp K*L*b + Real.exp K*b))

theorem jetCost_nn (K : ℝ) (hL : 0 ≤ L) (hb : 0 ≤ b) : 0 ≤ jetCost K L b := by
  unfold jetCost
  positivity

theorem Profile.jet (h : Profile c d b L g) {s : ℝ} (hs : s ∈ Icc 0 c.δ) (x : ℝ) :
    |c.expTest g s x| + |deriv (c.expTest g s) x| + |Mild.spaceDeriv (c.expTest g) s x| ≤
      jetCost c.K L b * heatKernel (d/3) x := by
  let p := heatKernel (d/3) x
  have hL := h.Lnn
  have h₀ := h.bnn
  have hp : 0 ≤ p := heatKernel_nonneg _ _
  have hf := h.envelope x
  have hv : |g x| ≤ b*p := (le_add_of_nonneg_right (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hf)
  have hw : |deriv g x| ≤ b*p := (le_add_of_nonneg_left (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hf)
  have hz : |deriv (deriv g) x| ≤ b*p := (le_add_of_nonneg_left (by positivity)).trans hf
  have hm := c.multiplier_bound hs x
  have h₁ : |c.phase s * deriv c.A x| ≤ L := by
    rw [abs_mul,abs_of_nonneg (c.phase_mem hs).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (c.phase_mem hs).2).trans (h.first x)
  have h₂ : |c.phase s * deriv (deriv c.A) x| ≤ L := by
    rw [abs_mul,abs_of_nonneg (c.phase_mem hs).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (c.phase_mem hs).2).trans (h.second x)
  have h₃ : |deriv (c.multiplier s) x| ≤ Real.exp c.K * L := by
    rw [h.first_mult,abs_mul]
    exact mul_le_mul hm h₁ (abs_nonneg _) (Real.exp_pos _).le
  have h₄ : |deriv (deriv (c.multiplier s)) x| ≤ Real.exp c.K*L*L + Real.exp c.K*L := by
    rw [h.second_mult]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul (c.multiplier s x) (_ * deriv (deriv c.A) x),← h.first_mult]
    gcongr
  rw [h.first_test,h.second_test,expTest]
  apply (add_le_add (add_le_add le_rfl (abs_add_le _ _))
    ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _)))).trans
  simp only [abs_mul]
  unfold jetCost
  trans Real.exp c.K * (b*p) +
    (Real.exp c.K * L * (b*p) + Real.exp c.K * (b*p)) +
    (((Real.exp c.K*L*L + Real.exp c.K*L) * (b*p) + Real.exp c.K * L * (b*p)) +
      (Real.exp c.K * L * (b*p) + Real.exp c.K * (b*p)))
  · gcongr
  · unfold p; exact le_of_eq (by ring)

end Unified.Local16.Control
