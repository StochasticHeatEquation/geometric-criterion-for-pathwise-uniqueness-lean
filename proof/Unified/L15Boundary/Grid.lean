import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Deterministic row bounds for weighted parabolic labels. No regularity
of the weights beyond the stated radius bound is used here. -/

open Set
noncomputable section
namespace SHEUnified.PairFive

variable {ι : Type*} [Fintype ι] {ℓ p β C B a H q h : ℝ}

def ballMass (d w : ι → ℝ) (R : ℝ) :=
  ∑ f, if d f ≤ R then w f else 0

def shell (ℓ p R d : ℝ) : ℝ := if ℓ < d ∧ d ≤ R then d^(-p) else 0
def farPrice (ℓ p d : ℝ) : ℝ := if ℓ < d then (min 1 d)^(-p) else 0
def nearPrice (ℓ B d : ℝ) : ℝ := if d ≤ ℓ then B⁻¹ else 0

def series (C β p : ℝ) := C * (1/2:ℝ)^(-p) / (1-(1/2:ℝ)^(β-p))

theorem series_pos (hC : 0 < C) (gap : p < β) : 0 < series C β p :=
  div_pos (by positivity) (sub_pos.mpr (Real.rpow_lt_one (by norm_num)
    (by norm_num) (sub_pos.mpr gap)))

theorem shell_nn (hl : 0 < ℓ) (p R d : ℝ) : 0 ≤ shell ℓ p R d := by
  unfold shell
  split
  · rename_i e
    exact Real.rpow_nonneg (hl.trans e.1).le _
  · exact le_rfl

theorem far_nn (hl : 0 < ℓ) (p d : ℝ) : 0 ≤ farPrice ℓ p d := by
  unfold farPrice
  split
  · rename_i e
    exact Real.rpow_nonneg (le_min zero_le_one (hl.trans e).le) _
  · exact le_rfl

theorem near_nn (hb : 0 < B) (ℓ d : ℝ) : 0 ≤ nearPrice ℓ B d := by
  unfold nearPrice
  split <;> positivity

theorem half_step (C : ℝ) (gap : p < β) {R : ℝ} (hR : 0 < R) :
    series C β p * (R/2)^(β-p) + (R/2)^(-p) * (C*R^β) =
      series C β p * R^(β-p) := by
  have lt : (1/2:ℝ)^(β-p) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr gap)
  have eq : series C β p * (1-(1/2:ℝ)^(β-p)) = C * (1/2:ℝ)^(-p) :=
    div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
  have ep : R^(-p) * R^β = R^(β-p) := by
    rw [← Real.rpow_add hR,show -p+β = β-p by ring]
  rw [show R/2 = (1/2:ℝ)*R by ring,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hR.le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hR.le]
  calc
    _ = series C β p * (1/2:ℝ)^(β-p) * R^(β-p) +
        (C * (1/2:ℝ)^(-p)) * (R^(-p) * R^β) := by ring
    _ = _ := by rw [ep,← eq]; ring

theorem shell_step {R d w : ℝ} (hl : 0 < ℓ) (hp : 0 < p)
    (hR : 0 < R) (hw : 0 ≤ w) :
    shell ℓ p R d * w ≤ shell ℓ p (R/2) d * w +
      (R/2)^(-p) * (if d ≤ R then w else 0) := by
  have left := mul_nonneg (shell_nn hl p (R/2) d) hw
  have right : 0 ≤ (R/2)^(-p) * (if d ≤ R then w else 0) :=
    mul_nonneg (by positivity) (by split <;> positivity)
  by_cases e : ℓ < d ∧ d ≤ R
  · rw [shell, if_pos e, if_pos e.2]
    rcases le_total d (R/2) with small | large
    · rw [shell, if_pos (And.intro e.1 small)]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hw)
    · exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (half_pos hR) large (neg_nonpos.mpr hp.le)) hw).trans
        (le_add_of_nonneg_left left)
  · rw [shell,if_neg e,zero_mul]
    exact add_nonneg left right

/-- Induct down to the near cutoff. No bound below ℓ is requested. -/
theorem shell_row (hl : 0 < ℓ) (hp : 0 < p) (gap : p < β) (hC : 0 < C)
    (d w : ι → ℝ) (hw : ∀ f, 0 ≤ w f)
    (balls : ∀ R, ℓ ≤ R → R ≤ 2 → ballMass d w R ≤ C * R^β) :
    ∑ f, shell ℓ p 1 (d f) * w f ≤ series C β p := by
  have cut (R : ℝ) (hr : R ≤ ℓ) :
      ∑ f, shell ℓ p R (d f) * w f = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    have no : ¬ (ℓ < d f ∧ d f ≤ R) := fun h => h.1.not_ge (h.2.trans hr)
    rw [shell,if_neg no,zero_mul]
  have rows (n : ℕ) (R : ℝ) (hr : 0 < R) (le : R ≤ 1) (endpt : R ≤ 2^n * ℓ) :
      ∑ f, shell ℓ p R (d f) * w f ≤ series C β p * R^(β-p) := by
    induction n generalizing R with
    | zero =>
      rw [cut R (by simpa using endpt)]
      exact mul_nonneg (series_pos hC gap).le (Real.rpow_nonneg hr.le _)
    | succ n ih =>
      rcases le_total R ℓ with stop | cont
      · rw [cut R stop]
        exact mul_nonneg (series_pos hC gap).le (Real.rpow_nonneg hr.le _)
      have next : R/2 ≤ 2^n * ℓ := by rw [pow_succ] at endpt; linarith
      have inner := ih (R/2) (half_pos hr) (by linarith) next
      have outer := balls R cont (by linarith)
      refine (Finset.sum_le_sum (s := Finset.univ) (fun f _ =>
        shell_step (d := d f) hl hp hr (hw f))).trans ?_
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      exact (add_le_add inner (mul_le_mul_of_nonneg_left outer (by positivity))).trans_eq
        (half_step C gap hr)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/ℓ) (show (1:ℝ) < 2 by norm_num)
  simpa using rows n 1 zero_lt_one le_rfl ((div_lt_iff₀ hl).mp hn).le

theorem total_row (hℓ : ℓ ≤ 1) (d w : ι → ℝ) (diam : ∀ f, d f ≤ 2)
    (balls : ∀ R, ℓ ≤ R → R ≤ 2 → ballMass d w R ≤ C * R^β) :
    ∑ f, w f ≤ C * 2^β := by
  simpa [ballMass,diam] using balls 2 (by linarith) le_rfl

theorem far_row (hl : 0 < ℓ) (hℓ : ℓ ≤ 1) (hp : 0 < p) (gap : p < β) (hC : 0 < C)
    (d w : ι → ℝ) (diam : ∀ f, d f ≤ 2) (hw : ∀ f, 0 ≤ w f)
    (balls : ∀ R, ℓ ≤ R → R ≤ 2 → ballMass d w R ≤ C * R^β) :
    ∑ f, farPrice ℓ p (d f) * w f ≤ series C β p + C * 2^β := by
  have cmp (f : ι) : farPrice ℓ p (d f) * w f ≤ shell ℓ p 1 (d f) * w f + w f := by
    by_cases e : ℓ < d f
    · rw [farPrice,if_pos e]
      rcases le_total (d f) 1 with h | h
      · rw [min_eq_right h,shell,if_pos (And.intro e h)]
        exact le_add_of_nonneg_right (hw f)
      · rw [min_eq_left h,Real.one_rpow,one_mul]
        exact le_add_of_nonneg_left (mul_nonneg (shell_nn hl _ _ _) (hw f))
    · simp [farPrice,shell,e,hw f]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun f _ => cmp f)).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add (shell_row hl hp gap hC d w hw balls) (total_row hℓ d w diam balls)

theorem near_row (hl : 0 < ℓ) (hℓ : ℓ ≤ 1) (gap : p < β) (hC : 0 < C)
    (hb : 0 < B) (scale : ℓ^p = B) (d w : ι → ℝ)
    (balls : ∀ R, ℓ ≤ R → R ≤ 2 → ballMass d w R ≤ C * R^β) :
    ∑ f, nearPrice ℓ B (d f) * w f ≤ C := by
  have bd : ℓ^β ≤ B := (Real.rpow_le_rpow_of_exponent_ge hl hℓ gap.le).trans_eq scale
  have id (f : ι) : nearPrice ℓ B (d f) * w f = B⁻¹ * (if d f ≤ ℓ then w f else 0) := by
    by_cases h : d f ≤ ℓ <;> simp [nearPrice,h]
  simp_rw [id]
  rw [← Finset.mul_sum,inv_mul_le_iff₀ hb]
  exact (balls ℓ le_rfl (by linarith)).trans
    ((mul_le_mul_of_nonneg_left bd hC.le).trans_eq (mul_comm C B))

theorem cutoff (hh : 0 < h) (sh : h ≤ 1) (ha : 0 < a) (hH : a < H) (hq : 2 < q) :
    let p := q*H
    let B := h^a
    let ℓ := B^(1/p)
    0 < p ∧ 0 < B ∧ 0 < ℓ ∧ ℓ ≤ 1 ∧ Real.sqrt h ≤ ℓ ∧ ℓ^p = B := by
  have hp : 0 < q*H := mul_pos (by linarith) (ha.trans hH)
  have lt : 2*a < q*H := by nlinarith [mul_lt_mul_of_pos_right hq (ha.trans hH)]
  have hb := Real.rpow_pos_of_pos hh a
  have ub := Real.rpow_le_one hh.le sh ha.le
  dsimp only
  refine ⟨hp,hb,by positivity,Real.rpow_le_one hb.le ub (by positivity),?_,?_⟩
  · rw [Real.sqrt_eq_rpow,← Real.rpow_mul hh.le,← mul_div_assoc,mul_one]
    exact Real.rpow_le_rpow_of_exponent_ge hh sh ((div_le_iff₀ hp).mpr (by linarith))
  · rw [← Real.rpow_mul hb.le,one_div,inv_mul_cancel₀ hp.ne',Real.rpow_one]

def distance (t x : ι → ℝ) (e f : ι) : ℝ :=
  max |x e-x f| (Real.sqrt |t e-t f|)

theorem distance_symm (t x : ι → ℝ) (e f : ι) : distance t x e f = distance t x f e := by
  unfold distance
  rw [abs_sub_comm (x e),abs_sub_comm (t e)]

theorem diameter (t x : ι → ℝ) (ht : ∀ e, t e ∈ Icc (5/4:ℝ) (3/2))
    (hx : ∀ e, x e ∈ Icc (-1:ℝ) 1) (e f : ι) : distance t x e f ≤ 2 := by
  apply max_le
  · exact abs_le.mpr ⟨by linarith [(hx e).1,(hx f).2],by linarith [(hx e).2,(hx f).1]⟩
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num,abs_le.mpr
      ⟨by linarith [(ht e).1,(ht f).2],by linarith [(ht e).2,(ht f).1]⟩⟩


/-- The literal intersection of the shifted lattice with the closed rectangle. -/
def labels (h : ℝ) : Set (ℝ × ℝ) := {z |
    z.1 ∈ Icc (5/4:ℝ) (3/2) ∧ z.2 ∈ Icc (-1:ℝ) 1 ∧
    ∃ m n : ℤ, z.1 = 5/4 + 2*h*m ∧ z.2 = -1 + 2*Real.sqrt h*n}

theorem finite_labels (hh : 0 < h) : (labels h).Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/h)
  obtain ⟨M,hM⟩ := exists_nat_gt (1/Real.sqrt h)
  have hs := Real.sqrt_pos.mpr hh
  let f (p : Icc (0:ℤ) (N:ℤ) × Icc (0:ℤ) (M:ℤ)) : ℝ × ℝ :=
    (5/4 + 2*h*p.1.val, -1 + 2*Real.sqrt h*p.2.val)
  refine (Set.finite_range f).subset ?_
  rintro z ⟨ht,hx,m,n,em,en⟩
  have m₁ : (0:ℝ) ≤ m := by
    apply le_of_mul_le_mul_left _ hh
    nlinarith [ht.1]
  have m₂ : (m:ℝ) ≤ N := by
    apply le_of_mul_le_mul_left _ hh
    nlinarith [ht.2,(div_lt_iff₀ hh).mp hN]
  have n₁ : (0:ℝ) ≤ n := by
    apply le_of_mul_le_mul_left _ hs
    nlinarith [hx.1]
  have n₂ : (n:ℝ) ≤ M := by
    apply le_of_mul_le_mul_left _ hs
    nlinarith [hx.2,(div_lt_iff₀ hs).mp hM]
  refine ⟨(⟨m,?_,?_⟩,⟨n,?_,?_⟩),Prod.ext em.symm en.symm⟩
  · exact_mod_cast m₁
  · exact_mod_cast m₂
  · exact_mod_cast n₁
  · exact_mod_cast n₂

end SHEUnified.PairFive
