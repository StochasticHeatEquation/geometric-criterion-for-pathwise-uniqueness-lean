import VCPolyGeometry
import Unified.Joint104.ControlOrders
noncomputable section
namespace Old104Bernstein
open Joint104.Bernstein CertBoxes
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Joint104.Literal.Local
set_option maxHeartbeats 4000000

def literalRow (i : Fin 35) : Row := rows[i.val]'(by rw [data_orders.1]; exact i.isLt)
def literalInput (i : Fin 35) : Input :=
  inputs[i.val]'(by rw [← data_orders.2.1,data_orders.1]; exact i.isLt)
def literalBox (i : Fin 35) : Joint104.Literal.Box :=
  Joint104.Literal.boxes[i.val]'(by rw [← data_orders.2.2.1,data_orders.1]; exact i.isLt)

theorem literal_eq (i : Fin 35) : toBox (literalRow i) = box i.val := by
  fin_cases i <;> rfl

theorem literal_good (i : Fin 35) : Good (literalRow i) (literalInput i) (literalBox i) := by
  have h : i.val < (rows.zip (inputs.zip Joint104.Literal.boxes)).length := by
    rw [List.length_zip,List.length_zip,← data_orders.2.1,← data_orders.2.2.1,data_orders.1]
    simp
  have hx := data_orders.2.2.2 _ (List.getElem_mem h)
  rw [List.getElem_zip,List.getElem_zip] at hx
  exact hx

theorem literal_M (i : Fin 35) :
    CertLiteral.M (box i.val) = ((literalInput i).m:ℝ) / (literalInput i).q := by
  rw [← literal_eq i]
  exact good_M (literal_good i)

theorem literal_geometry (i : Fin 35) :
    ∃ p : CertDisc.LocalBox (box i.val), p.U.n = (literalBox i).nx ∧
      p.V.n = (literalBox i).nb := by
  rw [← literal_eq i]
  exact good_geometry (literal_good i)

theorem literal_coefficients (i : Fin 35) :
    ∃ ps, polys (literalRow i).weights = some ps ∧ ps.length = 26 ∧
      (∀ k : Fin 9, Rep (ps[k.val]?.getD []) 20 (Initial9.A19 (box i.val) k) ∧
        Rep (ps[k.val+9]?.getD []) 20 (Initial9.DA19 (box i.val) k)) ∧
      (∀ k : Fin 8, Rep (ps[k.val+18]?.getD []) 20 (Initial9.jq (box i.val) k)) ∧
      CertLiteral.M (box i.val) = (peak ps:ℝ) / unit := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ps,hp,hl,_⟩ := literal_good i
  have h : polys (box i.val).data = some ps := by rw [← literal_eq i]; exact hp
  exact ⟨ps,hp,hl,fun k => ⟨polys_A19 _ h k,polys_DA19 _ h k⟩,
    polys_J19 _ h,polys_M _ h⟩

open Old104Adapter Unified.Theory07.Grid

theorem literal_source (i : Fin 35) {d : Joint104.Control.Data}
    (hs : Joint104.Control.Source (literalInput i) (literalRow i) (literalBox i) d) :
    (∀ k : Fin 17, ∀ j : Fin 20,
       inside (toI (cells d.p k.val j.val)) (CertStream.B (box i.val) k.val j.val)) ∧
    (∀ k : Fin 9, ∀ j : Fin 20,
       inside (toI (cells d.h k.val j.val)) (CertStream.d (box i.val) k.val j.val)) ∧
    ∃ p : CertDisc.LocalBox (box i.val), p.U.n = (literalBox i).nx ∧
      p.V.n = (literalBox i).nb ∧
      ∀ z, localXReal (literalInput i) z = p.U.lo + (p.U.hi - p.U.lo)*z ∧
        localYReal (literalInput i) z = p.V.lo + (p.V.hi - p.V.lo)*z := by
  rw [← literal_eq i]
  obtain ⟨p,hx,hy⟩ := good_geometry (literal_good i)
  exact ⟨(source_grids hs).1,(source_grids hs).2,p,hx,hy,source_points (literal_good i) hs p⟩

end Old104Bernstein
