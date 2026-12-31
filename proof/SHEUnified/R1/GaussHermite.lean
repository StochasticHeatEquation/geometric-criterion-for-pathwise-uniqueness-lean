import Unified.Theory04.Exact
import Unified.Local19.Rodrigues

/- Exact Legendre norm and the first, sharp constant in the
   Gauss--Hermite bound. No numerical quadrature input is needed. -/
noncomputable section
open Polynomial MeasureTheory Finset
namespace SHEUnified.R1
open Unified.Theory04
open Unified.Local19 (Rule19 DiscBound nodalMass hermite_integral)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private theorem three_pair (n : ℕ) (q : ℝ[X]) :
    ((n : ℝ) + 2) * J (rodrigues (n+2) * q) =
      (2*(n : ℝ)+3) * J (X * rodrigues (n+1) * q) -
      ((n : ℝ)+1) * J (rodrigues n * q) := by
  have h := congrArg (fun p : ℝ[X] => J (p * q)) (three n)
  simpa only [sub_mul, mul_assoc, J_sub, J_scale] using h

private theorem pair_high (n : ℕ) :
    (2*(n : ℝ)+3) * J (X * rodrigues (n+1) * rodrigues n) =
    ((n : ℝ)+1) * J (rodrigues n * rodrigues n) := by
  have h := three_pair n (rodrigues n)
  rw [ortho (n+2) (rodrigues n) (by rw [degree_rod]; omega), mul_zero] at h
  exact sub_eq_zero.mp h.symm

private theorem pair_low (n : ℕ) :
    (2*(n : ℝ)+1) * J (X * rodrigues (n+1) * rodrigues n) =
    ((n : ℝ)+1) * J (rodrigues (n+1) * rodrigues (n+1)) := by
  cases n with
  | zero =>
    have h₀ : rodrigues 0 = 1 := by simp [rodrigues]
    have h₁ : rodrigues 1 = X := by simpa using rod_next 0
    norm_num [h₀, h₁]
  | succ n =>
    have h := three_pair n (rodrigues (n+2))
    have hz : J (rodrigues n * rodrigues (n+2)) = 0 := by
      rw [mul_comm]
      exact ortho (n+2) (rodrigues n) (by rw [degree_rod]; omega)
    rw [hz, mul_zero, sub_zero, mul_right_comm X] at h
    rw [Nat.cast_succ]
    linear_combination -h

/-- The squared norm is computed by pairing two adjacent recurrences.
    This avoids evaluating a high-degree polynomial by expansion. -/
theorem legendre_squared_norm (n : ℕ) :
    (2 * (n : ℝ) + 1) * J (rodrigues n * rodrigues n) = 2 := by
  induction n with
  | zero =>
    have h₀ : rodrigues 0 = 1 := by simp [rodrigues]
    norm_num [h₀, J]
  | succ n ih =>
    rw [Nat.cast_succ]
    apply mul_left_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)
    linear_combination (2*(n : ℝ)+1) * pair_high n -
      (2*(n : ℝ)+3) * pair_low n + ((n : ℝ)+1) * ih

private theorem choose_value : Nat.choose 38 19 = 35345263800 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose 38 19
  rw [show Nat.descFactorial 38 19 = 4299578163927654889881600000 by decide,
      show Nat.factorial 19 = 121645100408832000 by decide] at h
  omega

theorem legendre_leading :
    (rodrigues 19).leadingCoeff = (Nat.choose 38 19 : ℝ) / 2^19 := by
  have hm : ((X^2 - 1 : ℝ[X])^19).IsMonicOfDegree 38 := by
    have hm₀ : (X^2 - 1 : ℝ[X]).Monic := monic_X_pow_sub_one (by decide)
    refine ⟨?_, hm₀.pow _⟩
    have hd : (X^2 - 1 : ℝ[X]).natDegree = 2 := by
      simpa using (natDegree_X_pow_sub_C (n := 2) (1 : ℝ))
    rw [hm₀.natDegree_pow, hd]
  have hc : ((X^2 - 1 : ℝ[X])^19).coeff (19+19) = 1 := by
    change ((X^2 - 1 : ℝ[X])^19).coeff 38 = 1
    have hn := hm.2
    rwa [Monic, leadingCoeff, hm.1] at hn
  rw [leadingCoeff, degree_rod, rodrigues, coeff_C_mul, coeff_iterate_derivative,
    hc, nsmul_eq_mul, mul_one, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have ht : (0 : ℝ) < Nat.factorial 19 := by positivity
  change (2^19 * (Nat.factorial 19 : ℝ))⁻¹ * ((Nat.factorial 19 : ℝ) *
    (Nat.choose 38 19 : ℝ)) = _
  field_simp

private theorem legendre_monic_nodal (t : Fin 19 → ℝ) (ht : Function.Injective t)
    (hr : ∀ i, (rodrigues 19).eval (t i) = 0) :
    Lagrange.nodal univ t = C (2^19 / (Nat.choose 38 19 : ℝ)) * rodrigues 19 := by
  have hm : (Lagrange.nodal univ t).IsMonicOfDegree 19 :=
    ⟨by rw [Lagrange.natDegree_nodal, card_univ, Fintype.card_fin], Lagrange.nodal_monic⟩
  have hp : 0 < (Nat.choose 38 19 : ℝ) := by rw [choose_value]; norm_num
  have hn : (C (2^19 / (Nat.choose 38 19 : ℝ)) * rodrigues 19).IsMonicOfDegree 19 := by
    constructor
    · rw [natDegree_C_mul (by positivity : 2^19 / (Nat.choose 38 19 : ℝ) ≠ 0), degree_rod]
    · rw [Monic, leadingCoeff_mul, leadingCoeff_C, legendre_leading]
      field_simp
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht
  · intro i
    rw [eval_sub, Lagrange.eval_nodal_at_node (mem_univ i), eval_mul, hr, mul_zero, sub_zero]
  · simpa using hm.natDegree_sub_lt (by decide) hn

private theorem nodal_affine_eval (t : Fin 19 → ℝ) (ht : Function.Injective t)
    (hr : ∀ i, (rodrigues 19).eval (t i) = 0) (a h x : ℝ) :
    (Lagrange.nodal univ (fun i => a + h/2 * (1 + t i))).eval (a + h/2 * (1 + x)) =
      h^19 / (Nat.choose 38 19 : ℝ) * (rodrigues 19).eval x := by
  calc
    _ = (h/2)^19 * (Lagrange.nodal univ t).eval x := by
      rw [Lagrange.eval_nodal, Lagrange.eval_nodal]
      have hh : (h/2)^19 = ∏ _i : Fin 19, h/2 := by
        rw [prod_const, card_univ, Fintype.card_fin]
      rw [hh, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by ring
    _ = _ := by
      rw [legendre_monic_nodal t ht hr, eval_mul, eval_C]
      ring

/-- Exact integral of the squared monic nodal polynomial on any panel. -/
theorem exact_nodal_mass (t : Fin 19 → ℝ) (ht : Function.Injective t)
    (hr : ∀ i, (rodrigues 19).eval (t i) = 0) (a h : ℝ) (hh : 0 < h) :
    nodalMass (fun i => a + h/2 * (1 + t i)) a h =
      h^39 / (39 * (Nat.choose 38 19 : ℝ)^2) := by
  let f := fun x : ℝ => a + h/2 * (1 + x)
  let Q := Lagrange.nodal univ (fun i => f (t i))
  let H := fun y : ℝ => (Q.eval y)^2
  have hd (x : ℝ) : HasDerivAt f (h/2) x := by
    simpa only [mul_one] using! (((hasDerivAt_id' x).const_add 1).const_mul (h/2)).const_add a
  have hs := intervalIntegral.integral_comp_mul_deriv (a := -1) (b := 1)
    (f' := fun _ => h/2) (fun x _ => hd x) continuousOn_const
    (show Continuous H from Q.continuous.pow 2)
  rw [show f (-1) = a by simp [f], show f 1 = a+h by unfold f; ring,
    intervalIntegral.integral_of_le (show a ≤ a+h by linarith)] at hs
  have he (x : ℝ) :
      (H ∘ f) x * (h/2) =
      ((h^19 / (Nat.choose 38 19 : ℝ))^2 * (h/2)) *
        (rodrigues 19 * rodrigues 19).eval x := by
    change ((Lagrange.nodal univ (fun i => a+h/2*(1+t i))).eval (a+h/2*(1+x)))^2 *
      (h/2) = _
    rw [nodal_affine_eval t ht hr, eval_mul]
    ring
  simp_rw [he] at hs
  rw [intervalIntegral.integral_const_mul] at hs
  have hl : J (rodrigues 19 * rodrigues 19) = 2 / 39 := by
    have hn := legendre_squared_norm 19
    norm_num only [Nat.cast_ofNat] at hn
    linarith
  change (∫ s in Set.Ioc a (a+h), H s) = _
  rw [← hs]
  change ((h^19 / (Nat.choose 38 19 : ℝ))^2 * (h/2)) *
    J (rodrigues 19 * rodrigues 19) = _
  rw [hl]
  ring

private theorem constant_comparison (h b A : ℝ) (hh : 0 < h) (hb : 0 < b)
    (ha : 0 ≤ A) :
    A * h^39 / (39 * (Nat.choose 38 19 : ℝ)^2 * b^38) ≤
      2*A*h*(h/(4*b))^38 := by
  rw [choose_value]
  have hc : (1:ℝ) / (39 * (35345263800 : ℝ)^2) ≤ 2 / 4^38 := by norm_num
  push_cast
  calc
    _ = A * h^39 / b^38 * (1 / (39 * (35345263800 : ℝ)^2)) := by ring
    _ ≤ A * h^39 / b^38 * (2 / 4^38) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by rw [div_pow, mul_pow (4 : ℝ) b]; ring

/-- The exact Hermite bound and its looser corollary, for every ordering
    of the 19 distinct interior roots. Exactness is supplied internally. -/
theorem gauss_hermite_sharp (t : Fin 19 → ℝ) (ht : Function.Injective t)
    (hr : ∀ i, (rodrigues 19).eval (t i) = 0)
    (hi : ∀ i, t i ∈ Set.Ioo (-1 : ℝ) 1)
    {a h b A : ℝ} {f : ℝ → ℝ} (hh : 0 < h) (hb : 0 < b) (ha : 0 ≤ A)
    (hf : DiscBound (Set.Icc a (a+h)) f b A) :
    |(∫ s in Set.Ioc a (a+h), f s) -
      ∑ i, h/2 * legendreWeight (t i) * f (a+h/2*(1+t i))| ≤
        A * h^39 / (39 * (Nat.choose 38 19 : ℝ)^2 * b^38) ∧
    A * h^39 / (39 * (Nat.choose 38 19 : ℝ)^2 * b^38) ≤
      2*A*h*(h/(4*b))^38 := by
  let L : Unified.Local19.Legendre19 := ⟨t, hr, hi, ht, exact37 ht hr hi⟩
  let u := fun i => a + h/2 * (1 + t i)
  let w := fun i => h/2 * legendreWeight (t i)
  have hu : Function.Injective u := by
    intro i j hij
    unfold u at hij
    exact ht (add_left_cancel (mul_left_cancel₀ (by positivity : h / 2 ≠ 0)
      (add_left_cancel hij)))
  have hI (i) : u i ∈ Set.Ioo a (a+h) := by
    obtain ⟨h₁,h₂⟩ := hi i
    unfold u
    constructor <;> nlinarith
  have he (P : ℝ[X]) (hp : P.natDegree < 38) :
      (∫ s in Set.Ioc a (a+h), P.eval s) = ∑ i, w i * P.eval (u i) :=
    L.normalized.affine a h hh P hp
  refine ⟨(hermite_integral hu hI he hb ha hf).trans_eq ?_, constant_comparison h b A hh hb ha⟩
  unfold u
  rw [exact_nodal_mass t ht hr a h hh]
  ring

end SHEUnified.R1
end
