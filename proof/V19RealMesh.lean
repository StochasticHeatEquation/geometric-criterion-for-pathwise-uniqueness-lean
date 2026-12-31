import V19RealLeg
import V19RealFlat

noncomputable section
namespace V19Receipt
open Joint104 Joint104.Literal Joint104.Literal.Upstream
open Joint104.Literal.Fixed (I meshPoints)
open Unified.Local19 SHEUnified.R1 V19Table
open Old104Adapter Old104Semantic
open Unified.Theory07.Grid (inside Interval)
open Unified.Theory07.Grid.Fixed (divInt_mem add_mem mul_mem point_mem one_mem neg_mem)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512
local notation "toGrid" => Old104Adapter.toI

theorem mesh_at (i : ℕ) (hi : i < 115) (j : Fin 19) :
    meshPoints[i*19 + j.val]? = some (Fixed.affineMap i (root j) (Fixed.weight (root j))) := by
  have len (k : ℕ) : (Fixed.mapped k).length = 19 := by
    rw [Fixed.mapped_exact,List.length_map,Fixed.checkedRule.1]
  rw [meshPoints,tile_at Fixed.mapped len hi j.isLt,Fixed.mapped_exact,List.getElem?_map,
    List.getElem?_eq_getElem (by rw [Fixed.checkedRule.1];exact j.isLt)]
  rfl

theorem affine_real (i : ℕ) (j : Fin 19) {a h : ℝ}
    (ha : inside (toGrid (Fixed.cell i).1) a)
    (hh : inside (toGrid (Fixed.cell i).2) h) :
    let v := Fixed.affineMap i (root j) (Fixed.weight (root j))
    inside (toGrid v.1) (actualL.rule.nodeAt a h j) ∧
    inside (toGrid v.2) (actualL.rule.weightAt h j) := by
  have ht := root_mem j
  have hw := old_weight_mem j
  have hu := add_mem ha (divInt_mem (mul_mem (add_mem ht one_mem) hh) (by decide : (0:ℤ)<2))
  have hv := divInt_mem (mul_mem hw hh) (by decide : (0:ℤ)<2)
  have e₁ : a+(actualL.t j+1)*h/((2:ℤ):ℝ) = actualL.rule.nodeAt a h j := by
    change _ = a+h/2*(1+actualL.t j)
    push_cast
    ring
  have e₂ : actualL.rule.w j*h/((2:ℤ):ℝ) = actualL.rule.weightAt h j := by
    unfold Rule19.weightAt
    push_cast
    ring
  rw [e₁] at hu
  rw [e₂] at hv
  exact ⟨hu,hv⟩

theorem early_cell (i : Fin 90) :
    inside (toGrid (Fixed.cell i).1) (smallLeft i) ∧
    inside (toGrid (Fixed.cell i).2) (smallLeft i) := by
  have h := divInt_mem one_mem (by positivity : (0:ℤ)<2^(90-i.val))
  have e : 1 / ((2^(90-i.val):ℤ):ℝ) = smallLeft i := by
    have a : (Fin.revPerm i).val + 1 = 90 - i.val := by
      change 90 - (i.val+1) + 1 = _
      omega
    rw [smallLeft,a,div_pow,one_pow]
    push_cast
    rfl
  rw [e] at h
  rw [Fixed.cell,if_pos (by omega : i.val ≤ 90)]
  exact ⟨h,h⟩

theorem late_cell (i : Fin 25) :
    inside (toGrid (Fixed.cell (90+i.val)).1) (Rule19.lastLeft i) ∧
    inside (toGrid (Fixed.cell (90+i.val)).2) (Rule19.lastWidth i) := by
  by_cases h : i.val = 0
  · rw [Rule19.lastLeft,Rule19.lastWidth,if_pos h,if_pos h,h,Fixed.cell,if_pos (by decide)]
    have m := divInt_mem one_mem (by decide : (0:ℤ)<2^(90-(90+0):ℕ))
    norm_num at m
    exact ⟨m,m⟩
  · rw [Rule19.lastLeft,Rule19.lastWidth,if_neg h,if_neg h,Fixed.cell,if_neg (by omega)]
    have ha := add_mem (point_mem 2) (divInt_mem (point_mem (3*(((90+i.val:ℕ):ℤ)-91))) (by decide : (0:ℤ)<2))
    have hb := divInt_mem (point_mem 3) (by decide : (0:ℤ)<2)
    have e : ((2:ℤ):ℝ) + ((3*(((90+i.val:ℕ):ℤ)-91):ℤ):ℝ)/((2:ℤ):ℝ) =
        2 + ((i.val-1:ℕ):ℝ)*(3/2) := by
      rw [Nat.cast_sub (by omega : 1 ≤ i.val)]
      push_cast
      ring
    rw [e] at ha
    norm_num at hb
    exact ⟨ha,hb⟩

theorem mesh_small (p : SmallRow) {m : I × I} (h : meshPoints[small p]? = some m) :
    inside (toGrid m.1) (actualL.rule.smallNode p) ∧
    inside (toGrid m.2) (actualL.rule.weightAt (smallLeft p.1) p.2) := by
  rw [small,mesh_at p.1 (by omega) p.2] at h
  cases h
  exact affine_real _ p.2 (early_cell p.1).1 (early_cell p.1).2

theorem mesh_last (p : LastRow) {m : I × I} (h : meshPoints[1710+late p]? = some m) :
    inside (toGrid m.1) (actualL.rule.lastNode p) ∧
    inside (toGrid m.2) (actualL.rule.weightAt (Rule19.lastWidth p.1) p.2) := by
  have e : 1710+late p = (90+p.1.val)*19+p.2.val := by unfold late;omega
  rw [e,mesh_at _ (by omega) p.2] at h
  cases h
  exact affine_real _ p.2 (late_cell p.1).1 (late_cell p.1).2

theorem C_physical (l : Fin 32) (p : SmallRow) {m : I × I}
    (h : meshPoints[small p]? = some m)
    (safe : (lagDen (Cardinal.nodes 32) l).hi < 0 ∨ 0 < (lagDen (Cardinal.nodes 32) l).lo) :
    (project (scalarCardinal (Cardinal.nodes 32) l m.1)).contains
       (shiftedPanel.cardinal (actualL.rule.smallNode p) l) :=
  real_C l (mesh_small p h).1 safe

#print axioms C_physical
#print axioms mesh_last
end V19Receipt
