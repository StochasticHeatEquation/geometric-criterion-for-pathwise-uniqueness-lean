import Unified.Joint104.ZeroError
import RowError
noncomputable section
namespace Old104Geometry
open Joint104.Bernstein CertBoxes
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def field (ps : List Poly) (i : ℕ) := ps[if i < 9 then i else i+9]?.getD []
def deriv (ps : List Poly) (i : ℕ) := ps[i+9]?.getD []
def changeAt (ps : List Poly) (i k : ℕ) :=
  (get (field ps i) (k+1) - get (field ps i) k).natAbs
def jumping (ps : List Poly) (i : ℕ) :=
  (List.range 19).foldl (fun a k => max a (changeAt ps i k)) 0
def weighted (ps : List Poly) (i : ℕ) :=
  (List.range' 1 19).foldl
    (fun a k => max a ((get (deriv ps i) k).natAbs*(lcm19/k))) 0

structure Encoded (b : Box) (ps : List Poly) : Prop where
  value : ∀ i < 17, ∀ k < 20, (get (field ps i) k:ℝ) = unit * CertStream.B b i k
  slope : ∀ i < 9, ∀ k < 20, (get (deriv ps i) k:ℝ) = unit * CertStream.d b i k

private theorem bound (f : ℕ → ℕ) {a i : ℕ} {xs : List ℕ} (hi : i ∈ xs) :
    f i ≤ xs.foldl (fun k j => max k (f j)) a := by
  suffices aux : ∀ (l : List ℕ) (u : ℕ), f i ≤ u ∨ i ∈ l →
      f i ≤ l.foldl (fun k j => max k (f j)) u from aux xs a (.inr hi)
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro u h
    apply ih
    rcases h with h|h
    · exact .inl (h.trans (le_max_left _ _))
    · rcases List.mem_cons.mp h with e|e
      · exact .inl (e ▸ le_max_right _ _)
      · exact .inr e

theorem unit_pos : 0 < (unit:ℝ) := by norm_num [unit,factor]
theorem den_pos : 0 < (errorDen:ℝ) := by
  exact_mod_cast (show 0 < errorDen by decide +kernel)
theorem lcm_pos : 0 < (lcm19:ℝ) := by exact_mod_cast clears.1

variable {b : Box} {ps : List Poly}

theorem delta (h : Encoded b ps) {i : ℕ} (hi : i < 17) {k : ℕ} (hk : k < 19) :
    (changeAt ps i k:ℝ) = unit * |CertStream.B b i (k+1) - CertStream.B b i k| := by
  rw [changeAt,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,h.value i hi _ (by omega),
    h.value i hi _ (by omega),← mul_sub,abs_mul,abs_of_pos unit_pos]

theorem jump_bound (h : Encoded b ps) {i : ℕ} (hi : i < 17) :
    CertStream.L b i ≤ (jumping ps i:ℝ)/unit := by
  refine Finset.sup'_le _ _ ?_
  intro k _
  rw [le_div_iff₀ unit_pos,mul_comm,CertStream.jump,← delta h hi k.isLt]
  exact_mod_cast bound (changeAt ps i) (a := 0) (List.mem_range.mpr k.isLt)

theorem slope_bound (h : Encoded b ps) {i : ℕ} (hi : i < 9) :
    CertStream.N b i ≤ 19 * (weighted ps i:ℝ)/(unit*lcm19) := by
  have hup := unit_pos
  have hl := lcm_pos
  refine Finset.sup'_le _ _ ?_
  intro k _
  have hm : k.val+1 ∈ List.range' 1 19 := List.mem_range'.mpr ⟨k.val,k.isLt,by omega⟩
  have hmul : ((lcm19 / (k.val+1) : ℕ):ℝ) * ((k.val+1:ℕ):ℝ) = lcm19 := by
    exact_mod_cast (clears.2 _ hm).2
  have hd : (0:ℝ) < ((k.val+1:ℕ):ℝ) := by positivity
  have hdiv := (eq_div_iff hd.ne').mpr hmul
  have hlower : ((get (deriv ps i) (k.val+1)).natAbs * (lcm19/(k.val+1))) ≤ weighted ps i :=
    bound (fun j => (get (deriv ps i) j).natAbs*(lcm19/j)) (a:=0) hm
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hlower) (by norm_num : (0:ℝ) ≤ 19)) (by positivity))
  rw [CertStream.slope,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,h.slope i hi _ (by omega),
    abs_mul,abs_of_pos hup,hdiv]
  field_simp
  exact le_rfl

#print axioms delta
#print axioms jump_bound
#print axioms slope_bound
end Old104Geometry
end
