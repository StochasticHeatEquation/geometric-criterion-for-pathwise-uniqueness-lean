import Unified.Local16.TimeWeak

/-! The deterministic test in 4fc7a0a2, v2 short-spatial-control-proof.
Keep the derivative bound separate from the sup bound K. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Local16.WeakTime SheTheorem
open scoped NNReal ContDiff
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {c : Control a} {T : ℝ≥0} {d b L : ℝ} {g : ℝ → ℝ}

structure Profile (c : Control a) (d b L : ℝ) (g : ℝ → ℝ) : Prop where
  smoothA : ContDiff ℝ ∞ c.A
  smooth : ContDiff ℝ ∞ g
  bnn : 0 ≤ b
  Lnn : 0 ≤ L
  first : ∀ x, |deriv c.A x| ≤ L
  second : ∀ x, |deriv (deriv c.A) x| ≤ L
  envelope : ∀ x, |g x| + |deriv g x| + |deriv (deriv g) x| ≤ b * heatKernel (d/3) x

def phase (c : Control a) (s : ℝ) := 1 - s / c.δ
def multiplier (c : Control a) (s x : ℝ) := Real.exp (c.phase s * c.A x)
def expTest (c : Control a) (g : ℝ → ℝ) (s x : ℝ) := c.multiplier s x * g x
def expDt (c : Control a) (g : ℝ → ℝ) (s x : ℝ) := -(c.A x / c.δ) * c.expTest g s x

theorem expTest_dt (c : Control a) (g : ℝ → ℝ) (s x : ℝ) :
    HasDerivAt (fun t => c.expTest g t x) (c.expDt g s x) s := by
  have h := ((((hasDerivAt_id' s).div_const c.δ).const_sub 1).mul_const (c.A x)).exp.mul_const (g x)
  convert h using 1
  · rfl
  unfold expDt expTest multiplier phase
  ring

theorem Profile.mult_smooth (h : Profile c d b L g) (s : ℝ) :
    ContDiff ℝ ∞ (c.multiplier s) := (contDiff_const.mul h.smoothA).exp

theorem Profile.first_mult (h : Profile c d b L g) (s x : ℝ) :
    deriv (c.multiplier s) x = c.multiplier s x * (c.phase s * deriv c.A x) :=
  (((h.smoothA.differentiable (by simp) x).hasDerivAt.const_mul (c.phase s)).exp).deriv

theorem Profile.second_mult (h : Profile c d b L g) (s x : ℝ) :
    deriv (deriv (c.multiplier s)) x =
      c.multiplier s x * (c.phase s * deriv c.A x) * (c.phase s * deriv c.A x) +
      c.multiplier s x * (c.phase s * deriv (deriv c.A) x) := by
  have hA' := (h.smoothA.of_le (show ∞ + 1 ≤ ∞ by simp)).deriv'
  have hm := ((h.mult_smooth s).differentiable (by simp) x).hasDerivAt
  erw [show deriv (c.multiplier s) = _ from funext (h.first_mult s),
    (hm.mul ((hA'.differentiable (by simp) x).hasDerivAt.const_mul (c.phase s))).deriv,
    h.first_mult]

theorem Profile.first_test (h : Profile c d b L g) (s x : ℝ) :
    deriv (c.expTest g s) x = deriv (c.multiplier s) x * g x + c.multiplier s x * deriv g x :=
  (((h.mult_smooth s).differentiable (by simp) x).hasDerivAt.mul
    (h.smooth.differentiable (by simp) x).hasDerivAt).deriv

theorem Profile.second_test (h : Profile c d b L g) (s x : ℝ) :
    Mild.spaceDeriv (c.expTest g) s x =
      deriv (deriv (c.multiplier s)) x * g x + deriv (c.multiplier s) x * deriv g x +
      (deriv (c.multiplier s) x * deriv g x + c.multiplier s x * deriv (deriv g) x) :=
  second_mul (h.mult_smooth s) h.smooth x

theorem phase_mem (c : Control a) {s : ℝ} (hs : s ∈ Icc 0 c.δ) :
    c.phase s ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (div_le_one_of_le₀ hs.2 c.duration.le),
    sub_le_self _ (div_nonneg hs.1 c.duration.le)⟩

theorem multiplier_bound (c : Control a) {s : ℝ} (hs : s ∈ Icc 0 c.δ) (x : ℝ) :
    |c.multiplier s x| ≤ Real.exp c.K := by
  rw [multiplier,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (c.phase_mem hs).1).trans
    ((mul_le_of_le_one_left (abs_nonneg _) (c.phase_mem hs).2).trans (c.bounded x))

end Unified.Local16.Control
