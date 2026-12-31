import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
open Real
namespace Unified.Theory04

def den (v : ℝ) (s : ℂ) : ℂ := ↑(1-v) + (v : ℂ) * Complex.exp s
def mass (v x : ℝ) := 1-v + v * Real.exp x
def factor (i : ℕ) (v : ℝ) (s : ℂ) : ℂ :=
  ((19 : ℕ).choose i : ℂ) * ((v : ℂ) * Complex.exp s)^i * (↑(1-v) : ℂ)^(19-i) /
    den v s ^ 25

theorem mass_min {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    min 1 (Real.exp x) ≤ mass v x := by
  unfold mass
  rcases le_total 1 (Real.exp x) with h|h
  · rw [min_eq_left h]
    nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr h)]

theorem mass_pos {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    0 < mass v x :=
  lt_of_lt_of_le (lt_min zero_lt_one (Real.exp_pos x)) (mass_min hv x)

theorem project (v : ℝ) (s : ℂ) :
    Real.cos (s.im/2) * mass v s.re ≤ ‖den v s‖ := by
  let z : ℂ := ⟨0, -(s.im/2)⟩
  have hz : ‖Complex.exp z‖ = 1 := by rw [Complex.norm_exp]; exact Real.exp_zero
  have hi : (s+z).im = s.im/2 := by simp [z]; ring
  have hr : (s+z).re = s.re := by simp [z]
  calc
    _ = (den v s * Complex.exp z).re := by
      rw [den, add_mul, mul_assoc, ← Complex.exp_add, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.exp_re, Complex.exp_re, hi, hr]
      simp [z, mass, Real.cos_neg]
      ring
    _ ≤ _ := (Complex.re_le_norm _).trans (by rw [norm_mul, hz, mul_one])

theorem lower {v b : ℝ} {s : ℂ} (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hs : |s.im| ≤ b) (hb : b < π) :
    0 < Real.cos (b/2) * mass v s.re ∧ Real.cos (b/2) * mass v s.re ≤ ‖den v s‖ := by
  have h := (abs_nonneg s.im).trans hs
  have hπ := Real.pi_pos
  constructor
  · exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) (mass_pos hv _)
  · have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (s.im/2))
      (show b/2 ≤ π by linarith) (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
    rw [Real.cos_abs] at hc
    exact (mul_le_mul_of_nonneg_right hc (mass_pos hv _).le).trans (project v s)

theorem no_pole {v : ℝ} {s : ℂ} (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hs : |s.im| < π) : den v s ≠ 0 := by
  obtain ⟨hp, hl⟩ := lower (s := s) hv le_rfl hs
  exact norm_pos_iff.mp (hp.trans_le hl)

theorem analytic (i : ℕ) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    AnalyticOnNhd ℂ (factor i v) {s : ℂ | |s.im| < π} := by
  intro s hs
  have he : AnalyticAt ℂ (fun z : ℂ => (v : ℂ) * Complex.exp z) s :=
    (analyticAt_const (v := (v : ℂ))).mul analyticAt_cexp
  have hd : AnalyticAt ℂ (den v) s := (analyticAt_const (v := (↑(1-v) : ℂ))).add he
  exact (((analyticAt_const (v := ((19 : ℕ).choose i : ℂ))).mul (he.pow i)).mul
    (analyticAt_const (v := (↑(1-v) : ℂ)^(19-i)))).div
    (hd.pow 25) (pow_ne_zero _ (no_pole hv hs))

theorem binomial_term {n i : ℕ} (hi : i ≤ n) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (n.choose i : ℝ) * d^i * a^(n-i) ≤ (a+d)^n := by
  rw [add_comm, add_pow]
  have h := Finset.single_le_sum
    (f := fun j : ℕ => d^j * a^(n-j) * (n.choose j : ℝ))
    (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact le_trans (le_of_eq (by ring)) h

theorem residual {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    1 / mass v x ^ 6 ≤ max 1 (Real.exp (-6*x)) := by
  have hp := mass_pos hv x
  have hm := mass_min hv x
  rcases le_total 1 (Real.exp x) with h|h
  · rw [min_eq_left h] at hm
    apply le_trans _ (le_max_left _ _)
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ hm
  · rw [min_eq_right h] at hm
    apply le_trans _ (le_max_right _ _)
    rw [neg_mul, Real.exp_neg, show (6:ℝ)*x = (↑(6:ℕ):ℝ)*x by norm_num,
      Real.exp_natCast_mul, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (Real.exp_pos x).le hm 6)

theorem bound {i : ℕ} (hi : i ≤ 19) {v b : ℝ} {s : ℂ}
    (hv : v ∈ Set.Icc (0:ℝ) 1) (hs : |s.im| ≤ b) (hb : b < π) :
    ‖factor i v s‖ ≤ (Real.cos (b/2))⁻¹ ^ 25 * max 1 (Real.exp (-6*s.re)) := by
  obtain ⟨hp, hl⟩ := lower hv hs hb
  have hm := mass_pos hv s.re
  have hc : 0 < Real.cos (b/2) := pos_of_mul_pos_left hp hm.le
  have hn := binomial_term hi (sub_nonneg.mpr hv.2)
    (mul_nonneg hv.1 (Real.exp_pos s.re).le)
  simp only [factor, norm_div, norm_pow, norm_mul, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1, Complex.norm_exp,
    abs_of_nonneg (sub_nonneg.mpr hv.2)]
  calc
    _ ≤ mass v s.re ^ 19 / (Real.cos (b/2) * mass v s.re)^25 :=
      div_le_div₀ (by positivity) hn (by positivity) (pow_le_pow_left₀ hp.le hl 25)
    _ = (Real.cos (b/2))⁻¹ ^ 25 * (1 / mass v s.re ^ 6) := by
      rw [mul_pow, inv_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (residual hv _) (by positivity)


/-- The original polynomial shift from cert-data, specialized to degree 19. -/
def shifted (i : ℕ) (v : ℝ) (s : ℂ) : ℂ :=
  let u := (v : ℂ) * Complex.exp s / den v s
  (den v s ^ 6)⁻¹ * (((19 : ℕ).choose i : ℂ) * u^i * (1-u)^(19-i))

theorem shifted_eq {i : ℕ} (hi : i ≤ 19) (v : ℝ) : shifted i v = factor i v := by
  funext s
  by_cases hd : den v s = 0
  · simp [shifted, factor, hd]
  have h : 1 - (v : ℂ) * Complex.exp s / den v s = (↑(1-v) : ℂ) / den v s := by
    rw [← div_self hd, ← sub_div]
    simp [den]
  have hp : den v s ^ 25 = den v s ^ 6 * (den v s ^ i * den v s ^ (19-i)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hi]
  simp only [shifted, factor]
  rw [h, div_pow, div_pow, hp]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem shifted_analytic {i : ℕ} (hi : i ≤ 19) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    AnalyticOnNhd ℂ (shifted i v) {s : ℂ | |s.im| < π} := by
  rw [shifted_eq hi]
  exact analytic _ hv

theorem disc {i : ℕ} (hi : i ≤ 19) {v b : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1)
    (x : ℝ) (hb : b < π) (s : ℂ) (hs : s ∈ Metric.closedBall (x : ℂ) b) :
    AnalyticAt ℂ (shifted i v) s ∧
      ‖shifted i v s‖ ≤ (Real.cos (b/2))⁻¹ ^ 25 * max 1 (Real.exp (-6*(x-b))) := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hs
  have hy := (Complex.abs_im_le_norm (s - x)).trans hs
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hy
  have hx := (Complex.abs_re_le_norm (s - x)).trans hs
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hx
  refine ⟨shifted_analytic hi hv s (hy.trans_lt hb), ?_⟩
  rw [shifted_eq hi]
  have hc : 0 < Real.cos (b/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg s.im], by linarith⟩
  exact (bound hi hv hy hb).trans (mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (Real.exp_le_exp.mpr (by linarith [hx.1])))
    (by positivity))

/-- Closed substrip estimate for the original shift, including both Bernstein endpoints. -/
theorem strip {i : ℕ} (hi : i ≤ 19) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    AnalyticOnNhd ℂ (shifted i v) {s : ℂ | |s.im| < π} ∧
    ∀ b : ℝ, 0 ≤ b → b < π → ∀ s : ℂ, |s.im| ≤ b →
      0 < Real.cos (b/2) * mass v s.re ∧
      Real.cos (b/2) * mass v s.re ≤ ‖den v s‖ ∧
      ‖shifted i v s‖ ≤ (Real.cos (b/2))⁻¹ ^ 25 * max 1 (Real.exp (-6*s.re)) := by
  refine ⟨shifted_analytic hi hv, fun b _ hb s hs => ?_⟩
  rw [shifted_eq hi]
  exact ⟨(lower hv hs hb).1, (lower hv hs hb).2, bound hi hv hs hb⟩

/-- A common majorant for every closed disc with real centre at least a. -/
theorem discs {i : ℕ} (hi : i ≤ 19) {v a b : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hb : b < π) {x : ℝ} (hx : a ≤ x) :
    AnalyticOnNhd ℂ (shifted i v) (Metric.closedBall (x : ℂ) b) ∧
    ∀ s ∈ Metric.closedBall (x : ℂ) b,
      ‖shifted i v s‖ ≤ (Real.cos (b/2))⁻¹ ^ 25 * max 1 (Real.exp (-6*(a-b))) := by
  refine ⟨fun s hs => (disc hi hv x hb s hs).1, fun s hs => ?_⟩
  have h : 0 ≤ b := dist_nonneg.trans (Metric.mem_closedBall.mp hs)
  have hc : 0 < Real.cos (b/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  exact (disc hi hv x hb s hs).2.trans (mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (Real.exp_le_exp.mpr (by linarith))) (by positivity))

#print axioms mass_min
#print axioms mass_pos
#print axioms project
#print axioms lower
#print axioms no_pole
#print axioms analytic
#print axioms binomial_term
#print axioms residual
#print axioms bound
#print axioms discs
#print axioms strip
#print axioms shifted_eq
#print axioms shifted_analytic
#print axioms disc
end Unified.Theory04
