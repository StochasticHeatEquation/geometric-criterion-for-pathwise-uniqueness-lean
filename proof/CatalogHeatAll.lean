import CatalogHeatFirst

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem heat_moment (q p : ℝ) (k : ℕ) (hk : 94 ≤ k) (hl : k < 142) :
    HasRow q p (Heat.lower k) := by
  let i := (k-94)/3
  let z := Trans.geom i
  let Z := geomReal i
  let y := trueExps[i]?.getD one
  let w := trueNegExps[i]?.getD one
  let a := divide (mul z z) (add (add y (neg one)) (neg z))
  let s := mul w (add (add a (neg one)) z)
  have hi : i<16 := by omega
  have hz : Mem z Z := geom_mem i hi
  have hy : Mem y (exp Z) := heat_exp_mem hi
  have hw : Mem w (exp (-Z)) := heat_negExp_mem hi
  have hzpos : 0<Z := lt_of_lt_of_le
    (div_pos (by exact_mod_cast (geom_guards ⟨i,hi⟩).2.1) (by positivity)) (lower_real hz)
  have ha : Mem a (L29Moment.lam Z) := by
    have hm := (hz.mul hz).quot ((hy.sub one_ok).sub hz) (heat_moment_guard hi)
    simpa only [L29Moment.lam,pow_two] using hm
  have hs : Mem s (L29Moment.coef Z) := by
    exact hw.mul ((ha.sub one_ok).add hz)
  have hhalf := one_ok.int (d:=2) (by decide)
  have hsh := hs.int (d:=2) (by decide)
  have hs0 := Sparse.cons (11:Fin 19) hhalf.neg empty_sparse (by simp)
  have hs1 := Sparse.cons (4:Fin 19) hsh.neg hs0 (by simp)
  have hs2 := Sparse.cons (3:Fin 19) hsh.neg hs1 (by simp)
  have hs3 := Sparse.cons (9:Fin 19) ha.neg hs2 (by simp)
  have hs4 := Sparse.cons (0:Fin 19) ha hs3 (by simp)
  have eq : Heat.lower k = columns [(0,a),(9,neg a),(3,neg (divInt s 2)),
      (4,neg (divInt s 2)),(11,neg (divInt one 2))] := by
    funext j
    unfold Heat.lower Heat.values
    simp only [show ¬ k<94 by omega,hl,ite_false,ite_true]
    rfl
  rw [eq]
  exact sparse_rule (Rule.expT (q:=q) (p:=p) Z hzpos) hs4 (by intro Y; ring)

theorem heat_log_den (j : Fin 7) :
    let h := Trans.arg (j.val+12)
    0 < (add one (neg h)).lo ∧
      0 < (mul h (square (add one (neg h)))).lo := by
  have h : ∀ j : Fin 7, let h := Trans.arg (j.val+12)
      0 < (add one (neg h)).lo ∧ 0 < (mul h (square (add one (neg h)))).lo := by decide
  exact h j

theorem heat_last (q p : ℝ) (k : ℕ) (hk : 550 ≤ k) (hl : k < 564) :
    HasRow q p (Heat.lower k) := by
  let i := k-550+12
  let x := Trans.arg i
  let X := heatArgReal i
  let y := trueLogs[i]?.getD one
  have hi : i<26 := by omega
  have hx : Mem x X := heat_arg_mem i
  have hy : Mem y (log X) := heat_log_mem hi
  have hX := (heat_arg_bounds hi).2
  have hhalf := one_ok.int (d:=2) (by decide)
  by_cases h557 : k < 557
  · have hj : k-550 < 7 := by omega
    have hd := heat_log_den ⟨k-550,hj⟩
    let a := divide (neg y) (add one (neg x))
    let b := divide (add (add one (neg x)) (mul x y)) (mul x (square (add one (neg x))))
    let c := add a (mul b x)
    have ha : Mem a (L29Moment.base X) := hy.neg.quot (one_ok.sub hx) hd.1
    have hb : Mem b (L29Moment.slope X) := by
      have hr := ((one_ok.sub hx).add (hx.mul hy)).quot
        (hx.mul ((one_ok.sub hx).mul (one_ok.sub hx))) hd.2
      simpa only [b,Joint104.Literal.Catalogue.square,L29Moment.slope,pow_two] using hr
    have hc := ha.add (hb.mul hx)
    have hs0 := Sparse.cons (4:Fin 19) hhalf.neg empty_sparse (by simp)
    have hs1 := Sparse.cons (3:Fin 19) hhalf.neg hs0 (by simp)
    have hs2 := Sparse.cons (16:Fin 19) hb.neg hs1 (by simp)
    have hs3 := Sparse.cons (9:Fin 19) hc.neg hs2 (by simp)
    have hs4 := Sparse.cons (0:Fin 19) hc hs3 (by simp)
    have eq : Heat.lower k = columns [(0,c),(9,neg c),(16,neg b),
        (3,neg (divInt one 2)),(4,neg (divInt one 2))] := by
      funext j
      unfold Heat.lower Heat.values
      simp only [show ¬ k<94 by omega,show ¬ k<142 by omega,h557,ite_false,ite_true]
      rfl
    rw [eq]
    exact sparse_rule (Rule.logT (q:=q) (p:=p) X hX.1 hX.2) hs4 (by intro Y; ring)
  · have h9 := (one_ok.sub (hx.mul (one_ok.sub hy))).neg
    have h11 := (hx.int (d:=2) (by decide)).neg
    have hs0 := Sparse.cons (11:Fin 19) h11 empty_sparse (by simp)
    have hs1 := Sparse.cons (9:Fin 19) h9 hs0 (by simp)
    have hs2 := Sparse.cons (16:Fin 19) one_ok hs1 (by simp)
    have eq : Heat.lower k = columns [(16,one),(9,neg (add one (neg (mul x (add one (neg y)))))),
        (11,neg (divInt x 2))] := by
      funext j
      unfold Heat.lower Heat.values
      simp only [show ¬ k<94 by omega,show ¬ k<142 by omega,h557,ite_false,ite_true]
      rfl
    rw [eq]
    exact sparse_rule (Rule.heatT (q:=q) (p:=p) X hX.1 hX.2) hs2 (by intro Y; ring)

theorem catalog_heat : FixedClaim Heat.includeRow Heat.lower := by
  intro i c sel hk hl hs
  let k := (Base.spec c).choice
  by_cases h94 : k < 94
  · exact heat_first (bottom i) (top i) k hk h94
  by_cases h142 : k < 142
  · exact heat_moment (bottom i) (top i) k (by omega) h142
  have hh : 550 ≤ k ∧ k < 564 := by
    simp [Heat.includeRow] at hs
    omega
  exact heat_last (bottom i) (top i) k hh.1 hh.2

#print axioms heat_moment
#print axioms heat_log_den
#print axioms heat_last
#print axioms catalog_heat
end L18Link19.Direct
end
