import Unified.Theory05.Original
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
namespace Theory05

/-- The endpoint slacks determine a common lower bound on the second derivative.
No attainment of an interval infimum is required. -/
theorem cell_bound {f : ℝ → ℝ} {a b A B : ℝ}
    (hmesh : b = a + 1/128) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : f a ≤ A) (hb : f b ≤ B)
    (hla : ∀ x ∈ Set.Icc a b, f a - deriv (deriv f) x / 131072 ≤ A)
    (hlb : ∀ x ∈ Set.Icc a b, f b - deriv (deriv f) x / 131072 ≤ B)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    max 0 (f ((1-u)*a+u*b)) ≤ (1-u)*A+u*B := by
  let e := min (A-f a) (B-f b)
  have he : 0 ≤ e := le_min (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  let K := 65536*e
  let G := fun x : ℝ => f x + K*x*x
  have hG (x : ℝ) : HasDerivAt G (deriv f x + 2*K*x) x := by
    have h := (hf x).hasDerivAt.add (((hasDerivAt_id' x).const_mul K).mul (hasDerivAt_id' x))
    convert h using 1
    ring
  have hg : deriv G = fun x => deriv f x + 2*K*x := funext fun x => (hG x).deriv
  have hG' (x : ℝ) : HasDerivAt (deriv G) (deriv (deriv f) x + 2*K) x := by
    rw [hg]
    have h := (hf' x).hasDerivAt.add ((hasDerivAt_id' x).const_mul (2*K))
    rw [mul_one] at h
    exact h
  have hcv : ConvexOn ℝ (Set.Icc a b) G := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc a b)
      (fun x _ => (hG x).differentiableAt.differentiableWithinAt)
      (fun x _ => (hG' x).differentiableAt.differentiableWithinAt)
    intro x hx
    change 0 ≤ deriv (deriv G) x
    rw [(hG' x).deriv]
    have h : -(deriv (deriv f) x)/131072 ≤ e :=
      le_min (by linarith [hla x hx]) (by linarith [hlb x hx])
    unfold K
    linarith
  have hab : a ≤ b := by linarith
  have hc := hcv.2 (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    (sub_nonneg.mpr hu') hu (sub_add_cancel 1 u)
  simp only [smul_eq_mul,G] at hc
  have he' : (1-u)*e + u*e ≤ (1-u)*(A-f a)+u*(B-f b) :=
    add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) (sub_nonneg.mpr hu'))
      (mul_le_mul_of_nonneg_left (min_le_right ..) hu)
  have hgap : (1-u)*(K*a*a)+u*(K*b*b)-K*((1-u)*a+u*b)*((1-u)*a+u*b) ≤ e := by
    rw [hmesh]
    unfold K
    linarith only [mul_nonneg he (sq_nonneg (2*u-1))]
  exact max_le (add_nonneg (mul_nonneg (sub_nonneg.mpr hu') hA) (mul_nonneg hu hB))
    (by linarith only [hc, he', hgap])

#print axioms cell_bound
end Theory05
