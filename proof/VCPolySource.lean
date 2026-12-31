import VCPolyPeak
import Old104ConcreteSource
noncomputable section
namespace Old104Bernstein
open Joint104.Bernstein CertBoxes
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Old104Adapter Joint104.Control Unified.Theory07.Grid

def toBox (row : Row) : Box := ⟨row.id,row.x,row.y,row.lo,row.hi,row.weights⟩

theorem good_M {a : Joint104.Literal.Local.Input} {row : Row} {b : Joint104.Literal.Box}
    (hg : Good row a b) :
    CertLiteral.M (toBox row) = (a.m:ℝ) / a.q := by
  obtain ⟨_,_,_,_,_,_,hv,_,_,ps,hps,_,_,he⟩ := hg
  have hq : 0 < a.q := hv.2.1
  have hu : 0 < (unit:ℝ) := by exact_mod_cast unit_pos
  rw [polys_M (toBox row) (ps := ps) hps,
      div_eq_div_iff hu.ne' (by positivity : (a.q:ℝ) ≠ 0),mul_comm (a.m:ℝ)]
  exact_mod_cast he

def encode (z : ℤ) : OldI := Joint104.Literal.Width.ratio z unit

def cells (xs : List (List OldI)) (i j : ℕ) : OldI :=
  ((xs[i]?.getD [])[j]?).getD ⟨0,0⟩

theorem grid_row {xs : List Poly} {i : ℕ} (hi : i < xs.length)
    {a : Coeff} {v : ℕ → ℝ} (hp : Rep (xs[i]?.getD []) 20 a)
    (hv : ∀ j, (a j : ℝ) = v j) (j : Fin 20) :
    inside (toI (cells (xs.map (List.map encode)) i j.val)) (v j.val) := by
  have h := hp.real hv j.val
  have hl := hp.len
  rw [List.getElem?_eq_getElem hi,Option.getD_some] at h hl
  have hj : j.val < xs[i].length := by omega
  rw [Joint104.Bernstein.get,List.getElem?_eq_getElem hj,Option.getD_some] at h
  rw [cells,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,
    List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some,← h]
  simpa only [encode,Int.cast_natCast] using
    old_ratio_mem xs[i][j.val] unit (by exact_mod_cast unit_pos)

theorem coefficientGrid_mem (c : Box) {ps : List Poly} (h : polys c.data = some ps)
    (k : Fin 17) (j : Fin 20) :
    inside (toI (cells (coefficientGrid ps) k.val j.val)) (CertStream.B c k.val j.val) := by
  have hl := polys_length c h
  have h9 : (ps.take 9).length = 9 := by simp [hl]
  have hi : k.val < (fields ps).length := by simp [fields,hl]
  by_cases hk : k.val < 9
  · rw [CertStream.B,dite_eq_left hk]
    apply grid_row hi _ (Initial9.cast_A19 c ⟨k.val,hk⟩) j
    rw [fields,List.getElem?_append_left (by omega : k.val < (ps.take 9).length),
      List.getElem?_take,ite_eq_left hk]
    exact polys_A19 c h ⟨k.val,hk⟩
  · rw [CertStream.B,dite_eq_right hk,dite_eq_left k.isLt]
    apply grid_row hi _ (Initial9.jq_cast c ⟨k.val-9,by omega⟩) j
    rw [fields,List.getElem?_append_right (by omega : (ps.take 9).length ≤ k.val),h9,
      List.getElem?_drop,Nat.add_comm]
    exact polys_J19 c h ⟨k.val-9,by omega⟩

theorem derivativeGrid_mem (c : Box) {ps : List Poly} (h : polys c.data = some ps)
    (k : Fin 9) (j : Fin 20) :
    inside (toI (cells (derivativeGrid ps) k.val j.val)) (CertStream.d c k.val j.val) := by
  have hl := polys_length c h
  have hi : k.val < ((ps.drop 9).take 9).length := by simp [hl]
  rw [CertStream.d,dite_eq_left k.isLt]
  apply grid_row hi _ (Initial9.cast_DA19 c k) j
  rw [List.getElem?_take,ite_eq_left k.isLt,List.getElem?_drop,Nat.add_comm]
  exact polys_DA19 c h k

theorem source_grids {r : Joint104.Literal.Local.Input} {row : Row}
    {b : Joint104.Literal.Box} {d : Data} (hs : Source r row b d) :
    (∀ k : Fin 17, ∀ j : Fin 20,
       inside (toI (cells d.p k.val j.val)) (CertStream.B (toBox row) k.val j.val)) ∧
    (∀ k : Fin 9, ∀ j : Fin 20,
       inside (toI (cells d.h k.val j.val)) (CertStream.d (toBox row) k.val j.val)) := by
  obtain ⟨ps,h,hp,hd,_⟩ := source_fields hs
  rw [hp,hd]
  exact ⟨coefficientGrid_mem (toBox row) h,derivativeGrid_mem (toBox row) h⟩

end Old104Bernstein
