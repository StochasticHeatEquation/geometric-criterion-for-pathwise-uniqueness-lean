import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The analytic part of two-visits-proof.  The two variables of gap are
the lower observation and the ordered increment on one input. -/
noncomputable section
open Real
namespace Unified.VisitPair

def gap (y d : ℝ) := exp (-y) * (1 - exp (-d))

theorem gap_sub (y d : ℝ) : gap y d = exp (-y) - exp (-(y+d)) := by
  rw [gap, neg_add, exp_add]
  ring

theorem gap_nonneg {y d : ℝ} (hd : 0 ≤ d) : 0 ≤ gap y d :=
  mul_nonneg (exp_pos _).le (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hd)))

theorem gap_one {y : ℝ} (hy : 0 ≤ y) (d : ℝ) : gap y d ≤ 1 := by
  rw [gap_sub]
  exact (sub_le_self _ (exp_pos _).le).trans (exp_le_one_iff.mpr (neg_nonpos.mpr hy))

theorem gap_linear {y d : ℝ} (hy : 0 ≤ y) (hd : 0 ≤ d) :
    gap y d ≤ d := by
  have h : 1 - exp (-d) ≤ d := by linarith [add_one_le_exp (-d)]
  exact (mul_le_mul_of_nonneg_left h (exp_pos (-y)).le).trans
    (mul_le_of_le_one_left hd (exp_le_one_iff.mpr (neg_nonpos.mpr hy)))

theorem small_ball {y d c : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (h : y + d ≤ c) :
    d ≤ exp 1 * c * gap (y/c) (d/c) := by
  have h₁ : (y/c + d/c) ≤ 1 := by
    rw [← add_div]
    exact (div_le_one hc).mpr h
  have h₂ : exp (-1) * (d/c) ≤ gap (y/c) (d/c) := by
    calc
      _ ≤ exp (-(y/c + d/c)) * (exp (d/c) - 1) :=
        mul_le_mul (exp_le_exp.mpr (neg_le_neg h₁))
          (by linarith [add_one_le_exp (d/c)]) (div_nonneg hd hc.le) (exp_pos _).le
      _ = _ := by
        rw [mul_sub, ← exp_add, show -(y/c + d/c) + d/c = -(y/c) by ring,
          mul_one, gap_sub]
  calc
    d = exp 1 * c * (exp (-1) * (d/c)) := by
      rw [exp_neg]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

/-- z is the gap in the unit ball, M the total mass gap, h the lower heat
observation, j its increment.  No conditioning or comparison of two laws
is used in this pointwise bound. -/
theorem first_gate {y z h j M ε U c K : ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hzM : z ≤ M) (hh : 0 ≤ h)
    (hj : 0 ≤ j) (hjM : j ≤ K * M) (hε : 0 < ε) (hc : 0 < c) :
    gap (y + ε*h) (z + ε*j) ≤
      (if h ≤ U ∧ c ≤ y+z then z else 0) +
      (ε*K + exp (-(ε*U))) * M + (exp 1*c) * gap (y/c) (z/c) := by
  have m := hz.trans hzM
  have a := mul_le_mul_of_nonneg_left hjM hε.le
  have b : 0 ≤ exp (-(ε*U)) * M := mul_nonneg (exp_pos _).le m
  have d : 0 ≤ exp 1 * c * gap (y/c) (z/c) :=
    mul_nonneg (by positivity) (gap_nonneg (div_nonneg hz hc.le))
  have g := gap_linear (show 0 ≤ y + ε*h by positivity)
    (show 0 ≤ z + ε*j by positivity)
  by_cases hu : h ≤ U
  · by_cases hr : c ≤ y+z
    · rw [ite_eq_left ⟨hu,hr⟩]
      nlinarith only [g, a, b, d]
    · have k := small_ball hc hz (le_of_not_ge hr)
      rw [ite_eq_right (fun e => hr e.2)]
      nlinarith only [g, a, b, k]
  · rw [ite_eq_right (fun e => hu e.1)]
    have hu' : ε*U ≤ y + ε*h := by
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge hu) hε.le]
    have e : exp (-(y + ε*h)) * z ≤ exp (-(ε*U)) * M :=
      mul_le_mul (exp_le_exp.mpr (neg_le_neg hu')) hzM hz (exp_pos _).le
    have f : exp (-(y + ε*h)) * (ε*j) ≤ ε*j :=
      mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by
        have : 0 ≤ y + ε*h := by positivity
        linarith))
    have l := mul_le_mul_of_nonneg_left
      (show 1 - exp (-(z+ε*j)) ≤ z+ε*j by linarith [add_one_le_exp (-(z+ε*j))])
      (exp_pos (-(y + ε*h))).le
    rw [mul_add] at l
    unfold gap at d ⊢
    nlinarith only [l, e, f, a, d]

theorem half_test {y d t K : ℝ} (ht : 0 ≤ t) (htd : t ≤ d) (hy : 2*K ≤ y) :
    gap y t ≤ 2 * exp (-K) * gap (y/2) (d/2) := by
  have e : exp (-y) ≤ exp (-K) * exp (-(y/2)) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have l : 1 - exp (-t) ≤ 2 * (1 - exp (-(d/2))) := by
    have lt := exp_le_exp.mpr (neg_le_neg htd)
    rw [show -d = -(d/2) + -(d/2) by ring, exp_add] at lt
    nlinarith [sq_nonneg (1 - exp (-(d/2)))]
  have nn := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  unfold gap
  exact (mul_le_mul e l nn (by positivity)).trans_eq (by ring)

/-- b and h are the two lower tests at v.  d is the full f' gap.
The paid increment z uses the smaller ball only. -/
theorem second_gate {b h d z η ε K : ℝ}
    (hb : 0 ≤ b) (hh : 0 ≤ h) (hz : 0 ≤ z) (hzd : z/η ≤ d)
    (he : 0 < ε) (ht : 0 < η) (hk : 0 < K) :
    gap (b/η + ε*h) (z/η) ≤
      (if b ≤ (2*K + 2*K/ε)*η ∧ h ≤ 2*K + 2*K/ε then z else 0) / η +
      2 * exp (-K) * gap ((b/η + ε*h)/2) (d/2) := by
  have hz' := div_nonneg hz ht.le
  have hd := hz'.trans hzd
  have hrest : 0 ≤ 2 * exp (-K) * gap ((b/η + ε*h)/2) (d/2) :=
    mul_nonneg (by positivity) (gap_nonneg (by positivity))
  split
  · exact (gap_linear (by positivity) hz').trans (le_add_of_nonneg_right hrest)
  · rename_i fail
    have hl : 2*K ≤ b/η + ε*h := by
      by_cases ha : b ≤ (2*K + 2*K/ε)*η
      · have h₁ : 2*K/ε ≤ h := by
          have : 2*K + 2*K/ε < h := lt_of_not_ge (fun h' => fail ⟨ha,h'⟩)
          linarith
        have h₂ := (div_le_iff₀ he).mp h₁
        linarith [div_nonneg hb ht.le]
      · have h₁ := (le_div_iff₀ ht).mpr (le_of_not_ge ha)
        linarith [show 0 ≤ 2*K/ε by positivity, mul_nonneg he.le hh]
    rw [zero_div, zero_add]
    exact half_test hz' hzd hl

theorem discount {a : ℝ} (ha : 0 < a) : exp (-(1/a)) ≤ a := by
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (1/a)) ha.le
  rw [add_mul, div_mul_cancel₀ _ ha.ne'] at h
  linarith

structure FirstCut (A E K L : ℝ) where
  ε : ℝ
  U : ℝ
  c : ℝ
  pos : 0 < ε
  small : ε ≤ E
  upper : 0 < U
  low : 0 < c
  reserve : c + (ε*K + exp (-(ε*U))) + exp 1*c*L ≤ A

theorem first_constants {A E K L : ℝ} (ha : 0 < A) (he : 0 < E)
    (hk : 0 ≤ K) (hl : 0 ≤ L) : Nonempty (FirstCut A E K L) := by
  let a := A/4
  have ap : 0 < a := by unfold a; positivity
  let ε := min E (a/(K+1))
  have ep : 0 < ε := lt_min he (by positivity)
  let c := min a (a/(exp 1 * (L+1)))
  have cp : 0 < c := lt_min ap (by positivity)
  refine ⟨⟨ε,(1/a)/ε,c,ep,min_le_left _ _,by positivity,cp,?_⟩⟩
  rw [mul_div_cancel₀ _ ep.ne']
  have m := (le_div_iff₀ (show 0 < K+1 by positivity)).mp
    (show ε ≤ a/(K+1) from min_le_right _ _)
  have n := (le_div_iff₀ (show 0 < exp 1 * (L+1) by positivity)).mp
    (show c ≤ a/(exp 1 * (L+1)) from min_le_right _ _)
  have ac : 4*a = A := by unfold a; ring
  nlinarith only [ac, m, n, ep, discount ap, show c ≤ a from min_le_left _ _, mul_pos cp (exp_pos 1)]

theorem second_constants {A L : ℝ} (ha : 0 < A) (hl : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ 2 * exp (-K) * L ≤ A/2 := by
  let a := A/4/(L+1)
  have ap : 0 < a := by unfold a; positivity
  refine ⟨1/a, by positivity, ?_⟩
  have h := mul_le_mul_of_nonneg_right (discount ap) hl
  have m : a*(L+1) = A/4 := div_mul_cancel₀ _ (by positivity)
  nlinarith only [h, m, ap]

end Unified.VisitPair
