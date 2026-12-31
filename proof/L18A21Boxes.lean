import L18A20Finish
import V19ChosenTable

noncomputable section
namespace L18Link19
open Unified.Local19 CertDisc CertBoxes

def localBox21 (i : Fin 35) : LocalBox (box i) :=
  Classical.choice (instance_exists i i.isLt)

theorem panel_exact {p q : Unified.Local19.Panel} (a : p.lo = q.lo)
    (b : p.hi = q.hi) (c : p.n = q.n) : p = q := by
  cases p; cases q
  simp_all

theorem geometry_unique {b : Box} (q r : LocalBox b) : q = r := by
  have hx := panel_exact (q.ulo.trans r.ulo.symm) (q.uhi.trans r.uhi.symm)
    (q.minX.unique r.minX)
  have hy := panel_exact (q.vlo.trans r.vlo.symm) (q.vhi.trans r.vhi.symm)
    (q.minY.unique r.minY)
  cases q;cases r
  simp_all

theorem real_boxes (i : Fin 35) :
    ∃! q : LocalBox (box i),
      ∀ j < 15, Nonempty (CertStream.Discs q.U q.V j) := by
  exact ⟨localBox21 i,fun j hj => ⟨CertDisc.close i.isLt (localBox21 i) j hj⟩,fun _ _ => geometry_unique _ _⟩

theorem identified_table : V19Receipt.table = tab := rfl

#print axioms panel_exact
#print axioms geometry_unique
#print axioms real_boxes
#print axioms identified_table
end L18Link19
end
