import Unified.Theory05.Bridge
import Unified.Theory05.Cell
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Theory05
open MeasureTheory
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def density (f : ℝ → ℝ) (j : ℕ) (A t : ℝ) :=
  (max 0 (f t) / A) ^ exponent j

theorem density_cont {f : ℝ → ℝ} (hf : Continuous f) {j : ℕ} (hj : 0 < j) (A : ℝ) :
    Continuous (density f j A) :=
  ((continuous_const.max hf).div_const A).rpow_const
    (fun _ => Or.inr (zero_le_one.trans (exponent_ge hj)))

theorem integrate_chord {g : ℝ → ℝ} {a b l r : ℝ} (hg : Continuous g)
    (hab : b = a+1/128)
    (h : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → g ((1-u)*a+u*b) ≤ (1-u)*l+u*r) :
    (∫ t in a..b, g t) ≤ (l+r)/256 := by
  let c := 128*(r-l)
  let d := l-c*a
  have hc : Continuous (fun t : ℝ => d+c*t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hm : ∀ t ∈ Set.Icc a b, g t ≤ d+c*t := by
    intro t ht
    have hu := h (128*(t-a)) (by linarith [ht.1]) (by linarith [ht.2])
    rw [show (1-128*(t-a))*a+128*(t-a)*b = t by rw [hab]; ring] at hu
    exact hu.trans_eq (by unfold d c; ring)
  refine (intervalIntegral.integral_mono_on (by linarith : a ≤ b)
    (hg.intervalIntegrable _ _) (hc.intervalIntegrable _ _) hm).trans_eq ?_
  have hc₁ : Continuous (fun t : ℝ => c*t) := continuous_const.mul continuous_id
  rw [intervalIntegral.integral_add (f := fun _ => d) (g := fun t => c*t)
    intervalIntegrable_const (hc₁.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_id, smul_eq_mul, hab]
  unfold d c
  ring

theorem integrate_power {f : ℝ → ℝ} {a b L R A : ℝ} {j : ℕ}
    (hf : Continuous f) (hj : 0 < j) (ha : 0 < A) (hab : b = a+1/128)
    (hl : 0 ≤ L) (hr : 0 ≤ R)
    (h : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → max 0 (f ((1-u)*a+u*b)) ≤ (1-u)*L+u*R) :
    (∫ t in a..b, density f j A t) ≤
      ((L/A)^exponent j + (R/A)^exponent j)/256 := by
  apply integrate_chord (density_cont hf hj A) hab
  intro u hu hu'
  have hc := (convexOn_rpow (exponent_ge hj)).2
    (show L/A ∈ Set.Ici (0:ℝ) from div_nonneg hl ha.le)
    (show R/A ∈ Set.Ici (0:ℝ) from div_nonneg hr ha.le)
    (sub_nonneg.mpr hu') hu (sub_add_cancel 1 u)
  simp only [smul_eq_mul] at hc
  refine le_trans ?_ hc
  apply Real.rpow_le_rpow (div_nonneg (le_max_left ..) ha.le) _ (zero_le_one.trans (exponent_ge hj))
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (h u hu hu') ha.le

/-- Each raw endpoint and its corrected triple must enclose the same cell. -/
def Contact (p : Params) (s : ℤ) (f : ℝ → ℝ) (z : ℝ → Five) (x : Sample) :=
  f x.t = F p (s*p.rho) x.t x.W x.g ∧
  encloses x.q.1 (L p (X x.t x.W x.g)) ∧
  ∀ t : ℝ, |t-x.t| ≤ 1/128 →
    encloses x.q.2 (corrected (L p (X x.t x.W x.g)) (L p (z t)))

def cap (d : ℕ) (s : ℤ) (x : Sample) := unitAt d * value d s x.q

theorem corrected_cap {p s f z x} (hc : Contact p s f z x) (d : ℕ)
    {t : ℝ} (ht : |t-x.t| ≤ 1/128) :
    f x.t ≤ cap d s x ∧ f x.t - eval s (L p (z t))/131072 ≤ cap d s x := by
  have h := node_bound hc.2.1 (hc.2.2 t ht) d s
  rw [correction, original, ← hc.1] at h
  have hm := (max_le_iff.mp (max_le_iff.mp h).2)
  exact ⟨hm.1, (by unfold cap; linarith only [hm.2])⟩

theorem continuous_cell {p s f z} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f))
    (hz : ∀ t, deriv (deriv f) t = eval s (L p (z t))) (d : ℕ)
    {x y : Sample} (hx : Contact p s f z x) (hy : Contact p s f z y)
    (hxy : y.t = x.t+1/128) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    max 0 (f ((1-u)*x.t+u*y.t)) ≤ (1-u)*cap d s x+u*cap d s y := by
  apply cell_bound hxy hf hf'
    (mul_nonneg (unit_pos d).le (Nat.cast_nonneg _))
    (mul_nonneg (unit_pos d).le (Nat.cast_nonneg _))
    (corrected_cap hx d (t := x.t) (by norm_num)).1
    (corrected_cap hy d (t := y.t) (by norm_num)).1 _ _ hu hu'
  · intro t ht
    rw [hz]
    exact (corrected_cap hx d (t := t) (abs_le.mpr
      ⟨by linarith [ht.1],by linarith [ht.2]⟩)).2
  · intro t ht
    rw [hz]
    exact (corrected_cap hy d (t := t) (abs_le.mpr
      ⟨by linarith [ht.1],by linarith [ht.2]⟩)).2

#print axioms continuous_cell
#print axioms integrate_power
end Theory05
