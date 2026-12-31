import G04CatalogSuppGram
import L18A21Dispatch

noncomputable section
namespace L18Link19.Direct.CatalogSupplement
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
set_option maxRecDepth 12000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

def hPair (i : ℕ) := (auxiliary[6]?.getD [])[i]?.getD (0,1)
def hReal (i : ℕ) : ℝ := (hPair i).1/(hPair i).2

theorem hGuard (i : ℕ) (hi : i < 9) : 0 < (hPair i).1 ∧ 0 < (hPair i).2 := by
  have h : ∀ i : Fin 9, 0 < (hPair i).1 ∧ 0 < (hPair i).2 := by decide +kernel
  exact h ⟨i,hi⟩

theorem hMem (i : ℕ) (hi : i < 9) : Mem (Supplement.hAt i) (hReal i) := by
  have hd := (hGuard i hi).2
  simpa only [hReal,Supplement.hAt,hPair,Int.cast_natCast] using
    (point_ok (hPair i).1).int (d:= (hPair i).2) (by exact_mod_cast hd)

theorem norm_mem {h z : I} {R Z : ℝ} (hh : Mem h R) (hz : Mem z Z) :
    Mem (Supplement.norm h z) (CertAnalytic.tailNorm L29Rows.l R Z) := by
  let u := h*h*h
  let v := u*h*h
  have hu := (hh.mul hh).mul hh
  have hv := (hu.mul hh).mul hh
  have lpos : 0 < (mul (point 2) Supplement.l).lo := by decide +kernel
  have a := (((((point_ok 8).mul hz).mul hz).mul hu).int (d:=3) (by decide))
  have b := (((two_ok.mul hz).mul hu).int (d:=3) (by decide))
  have c := (((hz.mul hz).mul hv).int (d:=5) (by decide))
  have d := (((two_ok.mul l_mem).mul l_mem).mul ((hh.sub b).add c))
  have e := (a.add d).quot (two_ok.mul l_mem) lpos
  have f := one_ok.sub ((hz.mul hh).mul hh)
  have g := e.add (f.mul f)
  unfold CertAnalytic.tailNorm
  convert g using 1 <;> first | rfl | (push_cast; ring)

theorem tail (q p : ℝ) (k : ℕ) (hk : 142 ≤ k) (hu : k < 178) :
    HasRow q p (Supplement.lower k) := by
  let i := k-142
  let h := Supplement.hAt (i/4)
  let t := Forms.pick [43,65,80,94] (i%4)
  let d := add (mul h h) (divide (mul (point 2) h) Supplement.l)
  let z := divide one d
  let n := Supplement.norm h z
  let R := hReal (i/4)
  let T : ℝ := (([43,65,80,94][i%4]?.getD 0:ℤ):ℝ)/100
  have hi : i/4 < 9 := by omega
  have hR : 0 < R := by
    unfold R hReal
    obtain ⟨ha,hb⟩ := hGuard (i/4) hi
    positivity
  have hT : 0 ≤ T := by
    have ha : ∀ j : Fin 4, (0:ℤ) ≤ [43,65,80,94][j.val]?.getD 0 := by decide
    exact div_nonneg (by exact_mod_cast ha ⟨i%4, Nat.mod_lt _ (by decide)⟩) (by norm_num)
  have hh : Mem h R := hMem _ hi
  have ht : Mem t T := mem_pick _ _
  have hL := Supplement.guards.1
  have hD := Supplement.guards.2.2.2 (i/4) (List.mem_range.mpr hi)
  have hd : Mem d (R^2+2*R/L29Rows.l) := by
    simpa only [pow_two] using (hh.mul hh).add ((two_ok.mul hh).quot l_mem hL)
  have hz : Mem z (zR R) := by
    simpa only [zR,one_div] using one_ok.quot hd hD.1
  have hn := norm_mem hh hz
  have hA := ((two_ok.mul ht).sub (ht.mul ht)).quot hn hD.2
  have hB := (((two_ok.mul ht).mul hz).neg).quot hn hD.2
  have h6 := Sparse.cons (6:Fin 19) one_ok.neg empty_sparse (by simp)
  have h3 := Sparse.cons (3:Fin 19) hB h6 (by simp)
  have h0 := Sparse.cons (0:Fin 19) hA h3 (by simp)
  have eq : Supplement.lower k = columns [(0,(point 2*t-t*t)/n),(3,-(point 2*t*z)/n),(6,-one)] := by
    funext j
    unfold Supplement.lower Supplement.extra
    simp only [hu,ite_true]
    rfl
  rw [eq]
  apply sparse_rule (Rule.tail (q:=q) (p:=p) R T hR hT) h0
  intro Y
  ring

theorem supplement_all : FixedClaim Supplement.includeRow Supplement.lower := by
  intro i c sel hk hu h
  simp [Supplement.includeRow] at h
  rcases h.2 with (h|h)|h
  · exact tail (bottom i) (top i) _ h.1 h.2
  · exact gram (bottom i) (top i) _ h.1 h.2
  · exact sq5 (bottom i) (top i) _ h.1 h.2

#print axioms norm_mem
#print axioms tail
#print axioms supplement_all
end L18Link19.Direct.CatalogSupplement
end
