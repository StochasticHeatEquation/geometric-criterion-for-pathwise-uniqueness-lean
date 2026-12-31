import G04CatalogArcF1

noncomputable section
namespace L18Link19.Direct.CatalogArc
open Joint104 Literal Literal.Fixed Literal.Catalogue
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
open CatalogSupplement (l_mem)
set_option maxRecDepth 12000
set_option maxHeartbeats 500000
set_option exponentiation.threshold 1024
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

def xReal (i : ℕ) : ℝ := (([30,60,90,120,150,200,300,600,1000][i]?.getD 0:ℤ):ℝ)/100
def bReal (i : ℕ) : ℝ := (([-90,-60,-30,0,30,60,100,200,400][i]?.getD 0:ℤ):ℝ)/100

theorem xMem (i : ℕ) : Mem (Arc.xval i) (xReal i) := mem_pick _ _
theorem bMem (i : ℕ) : Mem (Arc.bval i) (bReal i) := mem_pick _ _

theorem xPos (i : ℕ) (hi : i<9) : 0<xReal i := by
  have h : ∀ j : Fin 9, (0:ℤ) < [30,60,90,120,150,200,300,600,1000][j.val]?.getD 0 := by decide
  exact div_pos (by exact_mod_cast h ⟨i,hi⟩) (by norm_num)

theorem bLower (i : ℕ) (hi : i<9) : -1 ≤ bReal i := by
  have h : ∀ j : Fin 9, (-100:ℤ) ≤ [-90,-60,-30,0,30,60,100,200,400][j.val]?.getD 0 := by decide
  unfold bReal
  rw [le_div_iff₀ (by norm_num)]
  have hh : (-100:ℝ) ≤ (([-90,-60,-30,0,30,60,100,200,400][i]?.getD 0:ℤ):ℝ) := by exact_mod_cast h ⟨i,hi⟩
  linarith

theorem xguards (i : ℕ) (hi : i<9) :
    0 < (add one (mul (Arc.xval i) (Arc.xval i))).lo ∧
    0 < (square (add one (mul (Arc.xval i) (Arc.xval i)))).lo := by
  have h : ∀ j : Fin 9, 0 < (add one (mul (Arc.xval j) (Arc.xval j))).lo ∧
    0 < (square (add one (mul (Arc.xval j) (Arc.xval j)))).lo := by decide +kernel
  exact h ⟨i,hi⟩

theorem index_mem (k : ℕ) (hk : k<42) :
    let i := Arc.indices[k]?.getD 0
    i < 81 ∧ 0 < (Arc.slope (Arc.bval (i/9)) (Arc.xval (i%9))).lo := by
  have hh : k<Arc.indices.length := by rw [← Arc.positive_slopes,Arc.slots_size]; exact hk
  have he := List.getElem?_eq_getElem hh
  have hm := List.mem_of_getElem? he
  have hh' : ∀ j, j ∈ Arc.indices → j<81 ∧ 0 < (Arc.slope (Arc.bval (j/9)) (Arc.xval (j%9))).lo := by
    intro j hj
    rw [← Arc.positive_slopes,Arc.slots,List.mem_filter] at hj
    simpa only [List.mem_range,decide_eq_true_eq] using hj
  simpa only [he,Option.getD_some] using hh' _ hm

theorem slope_mem {b x : I} {B X : ℝ} (hb : Mem b B) (hx : Mem x X)
    (hden : 0 < (square (add one (mul x x))).lo) :
    Mem (Arc.slope b x) (mult B X) := by
  have a := two_ok.quot l_mem Supplement.guards.1
  have n := (one_ok.add hb).add (((hb.sub one_ok).mul hx).mul hx)
  have d := one_ok.add (hx.mul hx)
  have h := (a.mul n).quot (d.mul d) hden
  unfold mult
  convert h using 1
  · rfl
  · have hu : (1+X*X:ℝ) ≠ 0 := by nlinarith [sq_nonneg X]
    have hl : (L29Rows.l:ℝ) ≠ 0 := by norm_num [L29Rows.l]
    field_simp [hu,hl]

theorem f2 (q p : ℝ) (k : ℕ) (hk : 196 ≤ k) (hu : k < 238) :
    HasRow q p (Arc.lower k) := by
  let i := Arc.indices[k-196]?.getD 0
  let b := Arc.bval (i/9)
  let x := Arc.xval (i%9)
  let B := bReal (i/9)
  let X := xReal (i%9)
  let s := Arc.slope b x
  let d := add one (mul x x)
  have hkk : k-196<42 := by omega
  obtain ⟨hi,hsp⟩ := index_mem (k-196) hkk
  have him : i%9<9 := Nat.mod_lt _ (by decide)
  have hid : i/9<9 := by omega
  have hb : Mem b B := bMem _
  have hx : Mem x X := xMem _
  have hs : Mem s (mult B X) := slope_mem hb hx (xguards _ him).2
  have hs' : 0 < mult B X := lt_of_lt_of_le (div_pos (by exact_mod_cast hsp) (by positivity)) (lower_real hs)
  have ha : Mem (Arc.input (18+i%9)) X := by
    unfold Arc.input
    simp only [show ¬ 18+i%9<18 by omega,ite_false, Nat.add_sub_cancel_left]
    exact hx
  have ht := angleAt_mem (by omega : 18+i%9<27) ha
  have hd := one_ok.add (hx.mul hx)
  have hX := hx.quot hd (xguards _ him).1
  have hv := ((two_ok.mul ((hb.mul ht).add hX)).sub ((hs.mul hx).mul l_mem)).quot pi_ok denominators.2.1
  have h0 := Sparse.cons (0:Fin 19) hv.neg empty_sparse (by simp)
  have h5 := Sparse.cons (5:Fin 19) hs.neg h0 (by simp)
  have h6 := Sparse.cons (6:Fin 19) hb h5 (by simp)
  have h14 := Sparse.cons (14:Fin 19) one_ok h6 (by simp)
  have eq : Arc.lower k = columns [(14,one),(6,b),(5,-s),(0,-((point 2*(b*Arc.angleAt (18+i%9)+x/d)-s*x*Supplement.l)/piGrid))] := by
    funext j
    unfold Arc.lower Arc.kernelTerms
    simp only [show ¬ k<196 by omega,ite_false]
    rfl
  rw [eq]
  apply sparse_rule (Rule.f2 (q:=q) (p:=p) B X (bLower _ hid) (xPos _ him) hs') h14
  intro Y
  rw [pow_two]
  ring

theorem arc_all : FixedClaim Arc.includeRow Arc.lower := by
  intro i c sel hk hu h
  simp [Arc.includeRow] at h
  by_cases hh : (Base.spec c).choice < 196
  · exact f1 (bottom i) (top i) _ h.1.2 hh
  · exact f2 (bottom i) (top i) _ (by omega) h.2

#print axioms index_mem
#print axioms slope_mem
#print axioms f2
#print axioms arc_all
end L18Link19.Direct.CatalogArc
end
