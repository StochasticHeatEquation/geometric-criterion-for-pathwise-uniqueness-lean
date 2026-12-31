import CatalogHeatAll
import G04TangentBase

noncomputable section
namespace L18Link19.Direct
open Joint104 Literal Literal.Fixed Literal.Catalogue Literal.Selection
open L29Rows Real Unified.Theory07
open Unified.Theory02 (Row evalRow)
open CertBoxes
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
set_option linter.unusedSimpArgs false

theorem catalog_box_edges (i : Fin 35) :
    Angular.edges[(box i).id]? = some (some ((box i).lo,(box i).hi)) := by
  fin_cases i <;> decide +kernel

def entropyPair (i : ℕ) : ℕ × ℕ := (auxiliary[i/11]?.getD [])[i%11]?.getD (0,1)
def entropyReal (i : ℕ) : ℝ := (entropyPair i).1 / (entropyPair i).2
def entropyLogs := (List.range 22).map (Trans.logGrid ∘ Entropy.value)
theorem entropy_pair_pos (j : Fin 22) : 0 < (entropyPair j).2 := by
  have h : ∀ j : Fin 22, 0 < (entropyPair j).2 := by decide
  exact h j
theorem entropy_value_mem (i : ℕ) (hi : i<22) :
    Mem (Entropy.value i) (entropyReal i) := by
  exact (point_ok (entropyPair i).1).int (by exact_mod_cast entropy_pair_pos ⟨i,hi⟩)
theorem entropy_value_pos (i : ℕ) (hi : i<22) :
    0<(Entropy.value i).lo ∧ 0<entropyReal i := by
  have h := (Entropy.logs_exact.2 i (List.mem_range.mpr hi)).1.1
  exact ⟨h,TangentProof.mem_pos (entropy_value_mem i hi) h⟩
theorem entropy_log_mem (i : ℕ) (hi : i<22) :
    Mem (entropyLogs[i]?.getD one) (log (entropyReal i)) := by
  have eq : entropyLogs[i]?.getD one = Trans.logGrid (Entropy.value i) := by
    simp [entropyLogs,List.getElem?_map,List.getElem?_range,hi]
  rw [eq]
  exact old_logGrid (entropy_value_mem i hi) (entropy_value_pos i hi).1

theorem catalog_entropy : ∀ i c, Selected i c → 767 ≤ (Base.spec c).choice →
    (Base.spec c).choice < 888 → AtRow i (Entropy.lower (Base.spec c)) := by
  intro b c sel hk hl
  let s := Base.spec c
  change 767 ≤ s.choice at hk
  change s.choice < 888 at hl
  let i := (s.choice-767)/11+11
  let k := (s.choice-767)%11
  let a := divInt (point (box b).lo) 1000
  let d := divInt (point (box b).hi) 1000
  let t := Entropy.value i
  let z := Entropy.value k
  let T := entropyReal i
  let Z := entropyReal k
  let y := entropyLogs[i]?.getD one
  let w := entropyLogs[k]?.getD one
  let q := bottom b
  let p := top b
  have hi : i < 22 := by omega
  have hk' : k < 22 := by omega
  have ha : Mem a q := by
    simpa only [a,q,bottom,Int.cast_natCast,Int.cast_ofNat] using (point_ok (box b).lo).int (d:=1000) (by decide)
  have hd : Mem d p := by
    simpa only [d,p,top,Int.cast_natCast,Int.cast_ofNat] using (point_ok (box b).hi).int (d:=1000) (by decide)
  have ht := entropy_value_mem i hi
  have hz := entropy_value_mem k hk'
  have hy := entropy_log_mem i hi
  have hw := entropy_log_mem k hk'
  have htp := entropy_value_pos i hi
  have hzp := entropy_value_pos k hk'
  let j := Entropy.upper (mul a y) (mul d y)
  let r := Entropy.upper (add (add one (neg a)) (divide a t)) (add (add one (neg d)) (divide d t))
  have hj := TangentProof.max_mem (ha.mul hy) (hd.mul hy)
  have hr := TangentProof.max_mem ((one_ok.sub ha).add (ha.quot ht htp.1))
    ((one_ok.sub hd).add (hd.quot ht htp.1))
  have h0 := (one_ok.sub hw).sub (hj.int (d:=2) (by decide))
  have h1 := (one_ok.quot hz hzp.1).neg
  have h4 := ((one_ok.sub ha).int (d:=2) (by decide)).neg
  have h3 := (hr.int (d:=2) (by decide)).neg
  have hs0 := Sparse.cons (3:Fin 19) h3 empty_sparse (by simp)
  have hs1 := Sparse.cons (4:Fin 19) h4 hs0 (by simp)
  have hs2 := Sparse.cons (1:Fin 19) h1 hs1 (by simp)
  have hs3 := Sparse.cons (0:Fin 19) h0 hs2 (by simp)
  have hedge : Angular.edges[s.box]? = some (some ((box b).lo,(box b).hi)) := by
    change Angular.edges[c.1]? = _
    rw [sel.2.1]
    exact catalog_box_edges b
  have eq : Entropy.lower s = columns [(0,add (add one (neg w)) (neg (divInt j 2))),
      (1,neg (divide one z)),(4,neg (divInt (add one (neg a)) 2)),(3,neg (divInt r 2))] := by
    funext l
    unfold Entropy.lower Entropy.terms
    rw [hedge]
    rfl
  change HasRow q p (Entropy.lower s)
  rw [eq]
  exact sparse_rule (Rule.plog (q:=q) (p:=p) T Z htp.2 hzp.2) hs3 (by
    intro Y; simp only [T,Z,Int.cast_ofNat,div_eq_mul_inv]; ring)

#print axioms catalog_box_edges
#print axioms entropy_value_mem
#print axioms entropy_log_mem
#print axioms catalog_entropy
end L18Link19.Direct
end
