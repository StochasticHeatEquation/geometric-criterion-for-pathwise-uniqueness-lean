import L35Mass
import L35Extra
import VCPolyLiteral
noncomputable section
namespace Old104Geometry
open Joint104.Bernstein CertBoxes
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

open Unified.Local19 CertDisc Old104Bernstein
variable {i : Fin 35} {row : Row} {r : Hist.Input} {c : Hist.Box}

theorem rowBox (hm : rows[i.val]? = some row) : toBox row = box i := by
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp hm
  exact literal_eq i

theorem originGeometry (p : LocalBox (box i))
    (hr : Joint104.Literal.Local.inputs[i.val]? = some r)
    (hm : rows[i.val]? = some row) (hg : Good row r c) : Geometry p r c :=
  actualGeometry p hr (congrArg Box.data (rowBox hm)) hg

theorem originAdjustment (p : LocalBox (box i))
    (hr : Joint104.Literal.Local.inputs[i.val]? = some r)
    (hm : rows[i.val]? = some row) (hg : Good row r c) :
    p.U.n = c.nx ∧ p.V.n = c.nb ∧
    CertTree.adj p.U p.V (CertLiteral.M (box i)) = (r.charge:ℤ) - r.deduction := by
  have g := originGeometry p hr hm hg
  exact ⟨g.nx,g.nb,adj_eq g⟩

theorem originExtra (hm : rows[i.val]? = some row) {es : List ℤ}
    (he : chargeAtZero row = some es) (j : ℕ) (hj : j < 15) :
    ⌈2^38 * CertStream.allowance (box i) j⌉ ≤ es[j]?.getD 0 := by
  obtain ⟨ps,hps,rfl⟩ := fromData he
  rw [show row.weights = (box i).data from congrArg Box.data (rowBox hm)] at hps
  exact extra_le (encoded hps) j hj

theorem literal_adjustment (i : Fin 35) (p : LocalBox (box i)) :
    p.U.n = (literalBox i).nx ∧ p.V.n = (literalBox i).nb ∧
    CertTree.adj p.U p.V (CertLiteral.M (box i)) =
      ((literalInput i).charge:ℤ) - (literalInput i).deduction := by
  apply originAdjustment p _ _ (literal_good i)
  · exact List.getElem?_eq_getElem (by rw [← data_orders.2.1,data_orders.1]; exact i.isLt)
  · exact List.getElem?_eq_getElem (by rw [data_orders.1]; exact i.isLt)

open Old104Adapter
theorem originPoints (p : LocalBox (box i)) (hm : rows[i.val]? = some row)
    (hg : Good row r c) {d : Joint104.Control.Data} (hs : Joint104.Control.Source r row c d) (z : ℝ) :
    localXReal r z = p.U.lo + (p.U.hi - p.U.lo)*z ∧
    localYReal r z = p.V.lo + (p.V.hi - p.V.lo)*z := by
  have aux (b : Box) (h : toBox row = b) (q : LocalBox b) :
      localXReal r z = q.U.lo + (q.U.hi - q.U.lo)*z ∧
      localYReal r z = q.V.lo + (q.V.hi - q.V.lo)*z := by
    subst b
    exact source_points hg hs q z
  exact aux _ (rowBox hm) p

#print axioms originGeometry
#print axioms originAdjustment
#print axioms literal_adjustment
#print axioms originExtra
#print axioms originPoints

theorem originNodes (p : LocalBox (box i)) (hm : rows[i.val]? = some row)
    (hg : Good row r c) {d : Joint104.Control.Data} (hs : Joint104.Control.Source r row c d) :
    (∀ j : Fin p.U.n, localXReal r (Old104Adapter.normalized j) = p.U.point j) ∧
    (∀ k : Fin p.V.n, localYReal r (Old104Adapter.normalized k) = p.V.point k) := by
  constructor
  · intro j
    rw [(originPoints p hm hg hs _).1,Old104Adapter.normalized,Panel.point,node]
    ring
  · intro k
    rw [(originPoints p hm hg hs _).2,Old104Adapter.normalized,Panel.point,node]
    ring

theorem originCharges (p : LocalBox (box i))
    (hr : Joint104.Literal.Local.inputs[i.val]? = some r)
    (hm : rows[i.val]? = some row) (hg : Good row r c) {es : List ℤ}
    (he : chargeAtZero row = some es) (j : ℕ) (hj : j < 15) :
    CertTree.adj p.U p.V (CertLiteral.M (box i)) + ⌈2^38 * CertStream.allowance (box i) j⌉ ≤
      (r.charge:ℤ) - r.deduction + es[j]?.getD 0 := by
  rw [(originAdjustment p hr hm hg).2.2]
  exact add_le_add le_rfl (originExtra hm he j hj)

#print axioms originNodes
#print axioms originCharges
end Old104Geometry
end
