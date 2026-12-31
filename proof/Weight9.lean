import Fold9
open Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open CertBoxes CertOps CertBatch CertConversion CertStream CertDisc CertTree CertOrdered SHEUnified.R1
noncomputable section
namespace Initial9
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512

def e10 : Encl 10 := by simpa using nn 10
def e13 : Encl 13 := by simpa using nn 13
def e17 : Encl 17 := by simpa using nn 17
def e25 : Encl 25 := by simpa using nn 25
def e119 : Encl 119 := by simpa using nn 119
def e100 : Encl 100 := by simpa using nn 100
theorem halfSafe : safe two := by unfold safe;left;decide
def minimum {x y : ℝ} (a : Encl x) (b : Encl y) : Encl (min x y) := by
  refine ⟨⟨min a.val.lo b.val.lo,min a.val.hi b.val.hi⟩,scaled.mpr ?_⟩
  have h := scaled.mp a.mem
  have g := scaled.mp b.mem
  simp only [Int.cast_min,min_mul_of_nonneg _ _ scale_pos.le]
  exact ⟨min_le_min h.1 g.1,min_le_min h.2 g.2⟩
def shapeE {x : ℝ} (a : Encl x) (ha : 0 < a.val.lo) : Encl (CertRows.shape x) := by
  have hx : 0 < x := by
    by_contra! hx
    have h := (scaled.mp a.mem).1.trans (mul_nonpos_of_nonpos_of_nonneg hx scale_pos.le)
    exact (not_lt_of_ge h) (by exact_mod_cast ha)
  have eq : CertRows.shape x = min 1 (10*((1/x-1)/2)-13/2) := by
    unfold CertRows.shape
    split
    next h =>
      have t : (5:ℝ)/2 ≤ 1/x := (le_div_iff₀ hx).mpr (by linarith)
      exact (min_eq_left (by linarith)).symm
    next h =>
      have t : 1/x ≤ (5:ℝ)/2 := (div_le_iff₀ hx).mpr (by linarith)
      exact (min_eq_right (by linarith)).symm
  rw [eq]
  exact minimum e1 (minus (mult e10 (ratio (minus (ratio e1 a (.inl ha)) e1) two halfSafe))
    (ratio e13 two halfSafe))

def packed {Z D A K P H : ℝ} {F : ℕ → ℝ}
    (z : Encl Z) (d : Encl D) (a : Encl A) (k : Encl K) (p : Encl P)
    (α : Encl H) (f : ∀ i, Encl (F i)) (hd : safe (mult two d)) (j : Fin 15) :
    Encl (CertRows.P Z D A K P H F j.val) := by
  have h25 : safe e25 := by unfold safe;left;decide
  have h100 : safe e100 := by unfold safe;left;decide
  match j with
  | 0 => exact (plus (plus (plus (mult (mult z a) (f 0)) (mult (mult (mult z k) d) (f 5))) (mult (ratio z two halfSafe) (f 1))) (mult (ratio z two halfSafe) (f 2)))
  | 1 => exact (plus (plus (plus (mult (mult (mult z (ratio e17 e25 h25)) d) (f 9)) (mult (mult (mult z (ratio e17 e25 h25)) (power d 2)) (f 10))) (mult (opp (mult (mult z (ratio e17 e25 h25)) d)) (f 11))) (mult (mult (mult (mult z (ratio e17 e25 h25)) α) p) (f 12)))
  | 2 => exact (plus (mult (opp (ratio (power z 2) (mult two d) hd)) (f 1)) (mult (opp (ratio (power z 2) (mult two d) hd)) (f 2)))
  | 3 => exact (plus (plus (mult (opp (ratio (power z 2) (mult two d) hd)) (f 1)) (mult (opp (ratio (power z 2) (mult two d) hd)) (f 2))) (mult (opp (ratio (power z 2) two halfSafe)) (f 6)))
  | 4 => exact (mult (opp (mult (mult two d) (ratio e119 e100 h100))) (f 3))
  | 5 => exact (plus (mult (plus (mult z a) (mult d (power (ratio e119 e100 h100) 2))) (f 3)) (mult (mult (mult z k) d) (f 7)))
  | 6 => exact (plus (plus (mult (mult (mult (mult z (ratio e17 e25 h25)) α) p) (f 12)) (mult (opp (mult (mult (mult z (ratio e17 e25 h25)) (plus α p)) d)) (f 13))) (mult (mult (mult z (ratio e17 e25 h25)) (power d 2)) (f 14)))
  | 7 => exact (plus (mult (opp (mult (mult (mult (mult two z) (ratio e17 e25 h25)) α) p)) (f 12)) (mult (mult (mult (mult (mult two z) (ratio e17 e25 h25)) α) d) (f 13)))
  | 8 => exact (plus (mult (minus (mult z a) (ratio d two halfSafe)) (f 4)) (mult (mult (mult z k) d) (f 8)))
  | 9 => exact (plus (mult (opp (mult (mult (mult z (ratio e17 e25 h25)) p) d)) (f 15)) (mult (mult (mult z (ratio e17 e25 h25)) (power d 2)) (f 16)))
  | 10 => exact (mult (ratio (plus z d) two halfSafe) (f 4))
  | 11 => exact (mult (mult (mult (mult z (ratio e17 e25 h25)) α) d) (f 15))
  | 12 => exact (mult (ratio z two halfSafe) (f 3))
  | 13 => exact (mult (opp e1) (f 0))
  | 14 => exact (plus (mult (opp e1) (f 0)) (mult (opp e1) (f 4)))
def delta (i l : ℕ) : Encl (if l=i then 1 else 0) := by
  split
  · exact e1
  · exact e0
def coef {x y : ℝ} (a : Encl x) (b : Encl y)
    (hx : 0 < a.val.lo) (hd : safe (mult two (scale a b))) (j : Fin 15) (i : Q) :
    Encl (w j x y i) :=
  packed (F := fun l => if l=key i then 1 else 0) (minus e1 b) (scale a b) (shapeE a hx)
    (ratio (minus (ratio e1 a (.inl hx)) e1) two halfSafe) (plus (scale a b) b)
    (plus e1 (plus (scale a b) b)) (delta (key i)) hd j
end Initial9
