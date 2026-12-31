import DotBias6.WPair
open Theory05.Walsh Theory05.Levy
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16 Unified.Couple
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {W : WhiteNoise P F} {c : Scheme 2} {γ d : ℝ} {s t T : ℝ≥0}

open SHEClosed.Actual
variable {ξ : ℝ} {A : Set ℝ} {hξ : 0 < ξ} {hI : A.OrdConnected}
  {hB : (2:ℝ) < 2 → Bornology.IsBounded A} {hFull : (2:ℝ) = 2 → A = univ}


open Theory05.Walsh.Grid
variable {σ : Ω → WithTop ℝ≥0}

variable {H J : Theory05.Walsh.Field Ω} {ι : ℕ}



theorem mirror_exp (x : ℝ) :
    2+x^2/4 ≤ exp x + exp (-x) := by
  have hp (y : ℝ) (hy : 0 ≤ y) : 2+y^2/4 ≤ exp y + exp (-y) := by
    have h := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (y/2)) 2
    rw [sq (exp _),← Real.exp_add,add_halves] at h
    linarith [Real.add_one_le_exp (-y)]
  rcases le_total 0 x with h|h
  · exact hp _ h
  · simpa only [neg_neg,neg_sq,add_comm (exp (-x))] using hp (-x) (neg_nonneg.mpr h)

theorem mirror_bound (a x b : ℝ) (hb : a^2*b ≤ 1) :
    a^2*x^2 ≤ 8*(exp (a*x-a^2*b/2)+exp (-a*x-(-a)^2*b/2)-2+a^2*b) := by
  let y := -(a^2*b/2)
  have hy : 1-a^2*b/2 ≤ exp y := by unfold y;linarith [Real.add_one_le_exp (-(a^2*b/2))]
  have he : 1/2 ≤ exp y := by linarith
  have hd := mul_le_mul_of_nonneg_right (mirror_exp (a*x)) (Real.exp_pos y).le
  rw [add_mul (exp _) (exp _) _,← Real.exp_add,← Real.exp_add] at hd
  rw [neg_sq,neg_mul,sub_eq_add_neg,sub_eq_add_neg (-(a*x))]
  change _ ≤ 8 * (exp (a*x+y) + exp (-(a*x)+y) - 2 + a^2*b)
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (a*x))]

theorem mirror_mean {Q : Measure Ω} [IsFiniteMeasure Q]
    {X Y U V : Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hu : Integrable U Q) (hv : Integrable V Q) (hy : Integrable Y Q)
    (he : (∫ ω, U ω ∂Q) = ∫ _ : Ω, (1:ℝ) ∂Q)
    (hf : (∫ ω, V ω ∂Q) = ∫ _ : Ω, (1:ℝ) ∂Q)
    (hY : ∀ᵐ ω ∂Q, 0 ≤ Y ω)
    (hx : ∀ᵐ ω ∂Q, a^2*(X ω)^2 ≤ 8*(U ω+V ω-2+a^2*Y ω)) :
    (∫⁻ ω, ENNReal.ofReal ((X ω)^2) ∂Q) ≤
      8 * ∫⁻ ω, ENNReal.ofReal (Y ω) ∂Q := by
  let D := fun ω => (8/a^2) * (U ω+V ω-2+a^2*Y ω)
  have hi : Integrable D Q :=
    (((hu.add hv).sub (integrable_const _)).add (hy.const_mul _)).const_mul _
  have hd : ∀ᵐ ω ∂Q, (X ω)^2 ≤ D ω := by
    filter_upwards [hx] with ω h
    unfold D
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    rwa [mul_comm]
  refine (lintegral_mono_ae (hd.mono fun ω h => ENNReal.ofReal_le_ofReal h)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (hd.mono fun ω h => (sq_nonneg _).trans h),
    ← ofReal_integral_eq_lintegral_ofReal hy hY]
  have hi' : (∫ ω, D ω ∂Q) = 8 * ∫ ω, Y ω ∂Q := by
    unfold D
    have h₁ : Integrable (fun ω => U ω+V ω) Q := hu.add hv
    have h₂ : Integrable (fun ω => U ω+V ω-2) Q := h₁.sub (integrable_const _)
    rw [integral_const_mul,integral_add h₂ (hy.const_mul _),
      integral_sub h₁ (integrable_const _),integral_add hu hv,he,hf,
      integral_const_mul,integral_const,integral_const,smul_eq_mul,smul_eq_mul]
    field_simp
    <;> ring
  rw [hi',ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]

#print axioms mirror_mean
#print axioms mirror_bound
end DotBias6
