import Unified.Local19.Split

/-! Application of the separate gauss-hermite-remainder input, 25b7dffd.
Only this uniform rule property is used beyond the three Rule19 fields
for the nodes, signs and mass. -/

noncomputable section
open Real MeasureTheory Finset

namespace Unified.Local19.Rule19

set_option maxRecDepth 8192

variable (g : Rule19)

def panel (a h : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ n, g.weightAt h n * f (g.nodeAt a h n)

def GaussBound : Prop :=
  ∀ (f : ℝ → ℝ) (a h b A : ℝ), 0 < h → 0 < b → 0 ≤ A →
    DiscBound (Set.Icc a (a+h)) f b A →
    |(∫ s in Set.Ioc a (a+h), f s) - g.panel a h f| ≤ 2*A*h*(h/(4*b))^38

variable {x β v : ℝ} (hx : x ∈ Set.Icc (1/3) (1633/4000))
  (hβ : β ∈ Set.Icc 0 (1/2)) (hv : v ∈ Set.Icc 0 1) (i : Fin 20)
  (hg : g.GaussBound)

include hx hβ hv hg

theorem dyadic_error (j : ℕ) :
    let a := (1/2 : ℝ) ^ j
    let f := integrand x β v i
    |remainderAt f a - remainderAt f (2*a) - g.panel a a f| ≤
      128 * (2/3 : ℝ)^j * (2/7)^38 := by
  let a := (1/2 : ℝ) ^ j
  have ha : 0 < a := by unfold a; positivity
  have hd := integrand_power hx hβ hv i j
  change DiscBound (Set.Icc a (2*a)) _ (7*a/8) _ at hd
  rw [two_mul] at hd
  have h := hg _ a a _ _ ha (by positivity) (by positivity) hd
  rw [show a/(4*(7*a/8)) = 2/7 by field_simp; ring] at h
  change |remainderAt _ a - remainderAt _ (2*a) - _| ≤ _
  rw [two_mul, remainder_sub (integrand_integrable hx hβ hv i) ha.le (by linarith)]
  refine h.trans_eq ?_
  rw [← (dyadic_majorant j).2.2]
  unfold a
  ring

theorem large_error {l : ℝ} (hl : 2 ≤ l) :
    let f := integrand x β v i
    |remainderAt f l - remainderAt f (l + 3/2) - g.panel l (3/2) f| ≤
      6000 * (15/56 : ℝ)^38 := by
  have h := hg _ l (3/2) _ _ (by norm_num) (by norm_num) (by norm_num)
    (integrand_large hx hβ hv i hl)
  dsimp only
  rw [remainder_sub (integrand_integrable hx hβ hv i) (by linarith) (by linarith)]
  exact h.trans_eq (by norm_num)

theorem small_sum_error :
    let f := integrand x β v i
    |remainderAt f cutoff - remainderAt f 1 -
      ∑ j, g.panel (smallLeft j) (smallLeft j) f| ≤ 256 * (2/7 : ℝ)^38 := by
  let f := integrand x β v i
  dsimp only
  rw [← telescoping_dyadic (remainderAt f), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ =>
    g.dyadic_error hx hβ hv i hg ((Fin.revPerm j).val+1)).trans ?_)
  rw [← sum_mul, ← mul_sum, Equiv.sum_comp Fin.revPerm
    (fun j : Fin 90 => (2/3 : ℝ) ^ (j.val+1)),
    Fin.sum_univ_eq_sum_range (fun j => (2/3 : ℝ) ^ (j+1))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp_rw [pow_succ]
  rw [← sum_mul]
  linarith [geom_sum_mul (2/3 : ℝ) 90, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2/3) 90]

theorem last_sum_error :
    let f := integrand x β v i
    |remainderAt f 1 - remainderAt f 38 -
      ∑ j, g.panel (lastLeft j) (lastWidth j) f| ≤
      128 * (2/7 : ℝ)^38 + 144000 * (15/56 : ℝ)^38 := by
  let f := integrand x β v i
  dsimp only
  rw [← telescoping_last (remainderAt f), ← sum_sub_distrib, Fin.sum_univ_succ]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [lastLeft, lastWidth, Fin.val_zero, ite_true, pow_zero, mul_one, one_add_one_eq_two]
      using g.dyadic_error hx hβ hv i hg 0
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have he (k : Fin 24) : 2 ≤ lastLeft k.succ := by
      simp [lastLeft]
    calc
      _ ≤ ∑ _k : Fin 24, 6000 * (15/56 : ℝ)^38 := by
        refine sum_le_sum fun k _ => ?_
        rw [show lastWidth k.succ = 3/2 by simp [lastWidth]]
        exact g.large_error hx hβ hv i hg (he k)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

theorem direct_error : |exactBasis x β v i - g.direct x β v i| ≤ directBudget := by
  let f := integrand x β v i
  let A := ∑ j, g.panel (smallLeft j) (smallLeft j) f
  let B := ∑ j, g.panel (lastLeft j) (lastWidth j) f
  have he : g.direct x β v i = A + B := by
    unfold direct
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [A, B, f, panel, smallWeight, lastWeight, smallNode, lastNode, integrand, mul_assoc]
  have h1 : |remainderAt f 0 - remainderAt f cutoff| ≤ 1/2 ^ 59 := by
    rw [remainder_sub (integrand_integrable hx hβ hv i) le_rfl
      (show 0 ≤ cutoff by unfold cutoff; positivity)]
    exact small_tail hx hβ hv i
  have h2 : |remainderAt f cutoff - remainderAt f 1 - A| ≤ 256 * (2/7 : ℝ)^38 :=
    g.small_sum_error hx hβ hv i hg
  have h3 : |remainderAt f 1 - remainderAt f 38 - B| ≤
      128 * (2/7 : ℝ)^38 + 144000 * (15/56 : ℝ)^38 := g.last_sum_error hx hβ hv i hg
  have h4 : |remainderAt f 38| ≤ exp (-38) := large_tail hx hβ hv i
  rw [he]
  change |remainderAt f 0 - (A+B)| ≤ directBudget
  unfold directBudget
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith [exp_pos (-38)]

attribute [local irreducible] direct discrete exactBasis

theorem full_error : |exactBasis x β v i - g.discrete x β v i| < 1 / 10 ^ 15 :=
  lt_trans (g.quadrature_error hx hβ hv i (g.direct_error hx hβ hv i hg))
    (by norm_num : (1.202 : ℝ) / 10 ^ 16 < 1 / 10 ^ 15)

omit hx hβ hv hg in
def Assembly.fromGauss {T : TestedTable} (a : g.Assembly amplitudeNode T)
    (h : g.GaussBound) : SharedTable :=
  Assembly.integralTable g a fun r k j l i =>
    g.direct_error (globalX.point_mem j) (globalBeta.point_mem l) (amplitude_mem r k) i h

end Unified.Local19.Rule19
