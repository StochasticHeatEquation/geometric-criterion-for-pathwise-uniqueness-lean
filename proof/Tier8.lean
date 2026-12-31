import Unified.R7.ExactRows
import Unified.Theory06.Global
import Unified.Theory02.Rows

noncomputable section
namespace L29Dual
open Unified.Theory06 Unified.Theory07 Unified.Theory07.Grid
open Unified.Theory02 (evalRow col evalCol Compatible)
open L29Rows (IntegerRow castRow)
open SHEUnified.Group24 MeasureTheory Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev V := Unified.Theory02.Row
def extend (r : IntegerRow) (i : ℕ) : ℤ := if h : i < 19 then r ⟨i,h⟩ else 0
def realRow (r : IntegerRow) : Row := fun i => (extend r i:ℝ)
theorem dot_real (r : IntegerRow) (n : ℝ → ℝ) (β : ℝ) :
    dot (realRow r) (R7Support.vec n β) = evalRow (castRow r) (actualY n β) := by
  rw [dot,← Fin.sum_univ_eq_sum_range]
  simp [evalRow,realRow,extend,R7Support.vec,castRow]

-- The ordered pairs stand for V and rV, respectively.
def vcol : Fin 6 → V :=
  ![col 0 1,col 6 1,col 0 1-col 6 1,col 9 1,col 0 1-col 9 1,col 1 1]
def rcol : Fin 6 → V :=
  ![col 1 1,col 7 1,col 1 1-col 7 1,col 10 1,col 1 1-col 10 1,col 2 1]
def low (s : ℝ) (i : Fin 6) : V := s • vcol i - rcol i
def high (t : ℝ) (i : Fin 6) : V := rcol i - t • vcol i
def sec (s t : ℝ) : V := col 2 1 - col 1 (s+t) + col 0 (s*t)

theorem v_rules {Y : V} (h0 : Y 0 = 1) (h2 : Y 2 = Y 1 ^ 2)
    (h7 : Y 7 = Y 1 * Y 6) (h10 : Y 10 = Y 1 * Y 9)
    (h6 : 0 ≤ Y 6 ∧ Y 6 ≤ 1) (h9 : 0 ≤ Y 9 ∧ Y 9 ≤ 1) (h1 : 0 ≤ Y 1)
    (i : Fin 6) :
    0 ≤ evalRow (vcol i) Y ∧ evalRow (rcol i) Y = Y 1 * evalRow (vcol i) Y := by
  fin_cases i <;>
    simp [vcol,rcol,evalRow,Pi.sub_apply,sub_mul,sum_sub_distrib,evalCol,h0,h2,h7,h10] <;>
    try apply And.intro
  all_goals solve | ring | linarith [h6.1,h6.2,h9.1,h9.2]

def matrix (a b c d : ℕ) : List V :=
  let s := (a:ℝ)/b
  let t := (c:ℝ)/d
  if d = 0 then
    if a = 0 then [] else (List.finRange 6).map (low s)
  else ((List.finRange 6).flatMap fun i => [low s i,high t i]) ++ [sec s t]

theorem tier {Y : V} (h0 : Y 0 = 1) (h2 : Y 2 = Y 1 ^ 2)
    (h7 : Y 7 = Y 1 * Y 6) (h10 : Y 10 = Y 1 * Y 9)
    (h6 : 0 ≤ Y 6 ∧ Y 6 ≤ 1) (h9 : 0 ≤ Y 9 ∧ Y 9 ≤ 1) (h1 : 0 ≤ Y 1)
    {a b c d : ℕ} (hb : 0 < b) (hl : (a:ℝ) ≤ Y 1*b) (hu : d = 0 ∨ Y 1*d ≤ (c:ℝ))
    {m : V} (hm : m ∈ matrix a b c d) : evalRow m Y ≤ 0 := by
  have hL : (a:ℝ)/b ≤ Y 1 := (div_le_iff₀ (by positivity)).mpr hl
  have hU (hd : d ≠ 0) : Y 1 ≤ (c:ℝ)/d :=
    (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hd)).mpr (hu.resolve_left hd)
  have he (u w : V) : evalRow (u-w) Y = evalRow u Y-evalRow w Y := by
    simp only [evalRow,Pi.sub_apply,sub_mul,sum_sub_distrib]
  have lo (i : Fin 6) : evalRow (low ((a:ℝ)/b) i) Y ≤ 0 := by
    obtain ⟨hv,hr⟩ := v_rules h0 h2 h7 h10 h6 h9 h1 i
    rw [low,he,hr]
    have he' (s : ℝ) : evalRow (s • vcol i) Y = s * evalRow (vcol i) Y := by
      simp only [evalRow,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
    rw [he']
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right hL hv)
  unfold matrix at hm
  by_cases hd : d = 0
  · simp only [ite_eq_left hd] at hm
    split at hm
    · simp at hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact lo i
  simp only [ite_eq_right hd,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,
    or_false] at hm
  rcases hm with ⟨i,_,rfl|rfl⟩|rfl
  · exact lo i
  · obtain ⟨hv,hr⟩ := v_rules h0 h2 h7 h10 h6 h9 h1 i
    rw [high,he,hr]
    have he' (s : ℝ) : evalRow (s • vcol i) Y = s * evalRow (vcol i) Y := by
      simp only [evalRow,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
    rw [he']
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (hU hd) hv)
  · simp only [sec,evalRow,Pi.sub_apply,Pi.add_apply,add_mul,sub_mul,sum_add_distrib,
      sum_sub_distrib,evalCol,h0,h2]
    linarith only [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr (hU hd))]

def MatrixPass (a b c d : ℕ) (extra : List IntegerRow) :=
  List.Forall₂ (fun r m => Compatible (castRow r) m) extra (matrix a b c d)

theorem member {a b c d : ℕ} {xs : List IntegerRow} (h : MatrixPass a b c d xs)
    {r : IntegerRow} (hr : r ∈ xs) :
    ∃ m ∈ matrix a b c d, Compatible (castRow r) m := by
  unfold MatrixPass at h
  generalize matrix a b c d = ms at *
  induction h with
  | nil => simp at hr
  | cons he _ ih =>
    rcases List.mem_cons.mp hr with e|e
    · subst r; exact ⟨_,List.mem_cons_self,he⟩
    obtain ⟨m,hm,hc⟩ := ih e
    exact ⟨m,List.mem_cons_of_mem _ hm,hc⟩

variable {n : ℝ → ℝ} {β : ℝ}
def Valid (n : ℝ → ℝ) (β : ℝ) (base : List IntegerRow) :=
  ∀ r ∈ base, evalRow (castRow r) (actualY n β) ≤ 0

theorem extend_valid {base extra : List IntegerRow}
    (hy : Bounds (R7Support.vec n β)) (ok : Valid n β base)
    {a b c d : ℕ} (hx : MatrixPass a b c d extra) (hb : 0 < b)
    (hl : (a:ℝ) ≤ R7Support.vec n β 1*b) (hu : d = 0 ∨ R7Support.vec n β 1*d ≤ (c:ℝ))
    {r : IntegerRow} (hr : r ∈ base ++ extra) : dot (realRow r) (R7Support.vec n β) ≤ 0 := by
  rw [dot_real]
  rcases List.mem_append.mp hr with h|h
  · exact ok r h
  obtain ⟨m,hm,hc⟩ := member hx h
  have hn (i : Fin 19) : 0 ≤ actualY n β i := by
    simpa [R7Support.vec] using hy.pos i.val i.isLt
  refine Unified.Theory02.transfer ((Unified.Theory02.halfLines _ _).mpr hc)
    (fun _ => le_rfl) hn ?_
  exact tier (Y := actualY n β) rfl rfl rfl rfl
    ⟨hn 6,hy.small 6 (by decide)⟩ ⟨hn 9,hy.small 9 (by decide)⟩ (hn 1) hb hl hu hm

#print axioms extend_valid
end L29Dual
