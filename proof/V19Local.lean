import V19Geom
import V19Interpret
import V21ControlDirect
import LiteralShapeV19

noncomputable section
open Unified.Theory06 Unified.Local19
open CertBoxes CertConversion CertLiteral SHEUnified.R1 SHEUnified.Group24
open CertOrdered CertPaper CertAmp MeasureTheory Finset CertTree
open Unified.Theory07 (Density)
open Unified.Theory07.Grid (actualY)
namespace V19Row
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open L29Dual (P R)

/-- A finite control array with the original direct divisions can be
    used at the ordinary interface without identifying the two roundings. -/
theorem of_direct {i : Fin 35} (q : CertDisc.LocalBox (box i))
    {D : TableArray ℤ} {α : Type} {trees : Panels → Branch α}
    (test : V21Literal.passDirect q i.isLt D trees) : ControlTest q D trees :=
  ⟨V21Literal.matDirect q D i.isLt,test⟩

/-- The entire continuous part of LocalTests, on every leaf that
    contains the given point and for every old panel containing v. -/
theorem analytic_point {i : Fin 35} (q : CertDisc.LocalBox (box i))
    {D : TableArray ℤ} (htab : TableTest D) {α : Type} {trees : Panels → Branch α}
    (test : ControlTest q D trees) {x β v : ℝ} (h : CertSign.InBox (box i) x β)
    (k : ℕ) (hk : k < 56) (t : ℝ) (ht : UnitPt t)
    (e : mix t (Unified.Theory06.edge k) (Unified.Theory06.edge (k+1)) = v) :
    atPoint (P (box i) x β v) t x β q.U.lo q.U.hi q.V.lo q.V.hi
      (tree (trees (panelOf k hk))) := by
  obtain ⟨hv,et⟩ := old_panel k hk ht e
  have major := (CertPaper.controls i.isLt q htab trees test h (panelOf k hk) hv).2
  intro u w hu hw ex eb A s z leaf j hj
  have ux := (unit_of_mix (q := q.U) hu ex).2
  have wb := (unit_of_mix (q := q.V) hw eb).2
  rw [ux,wb] at major
  have bound := major A s z leaf j hj
  rw [et] at bound
  rw [stored_label (box i) x β v j hj]
  exact bound

def packedPanels {α : Type} (Y : Row) (trees : Panels → Branch α) : Prop :=
  ∀ s, replayTree Y (tree (trees s))

theorem local_tests {i : Fin 35} (q : CertDisc.LocalBox (box i))
    {D : TableArray ℤ} (htab : TableTest D) {α : Type} {trees : Panels → Branch α}
    (test : ControlTest q D trees) {x β v : ℝ} (h : CertSign.InBox (box i) x β)
    {Y : Row} (replay : packedPanels Y trees) :
    ∀ k < 56, ∀ t, UnitPt t →
      mix t (Unified.Theory06.edge k) (Unified.Theory06.edge (k+1)) = v →
      LocalTests Y (P (box i) x β v) t x β q.U.lo q.U.hi q.V.lo q.V.hi := by
  intro k hk t ht et
  exact legacy_tree (replay (panelOf k hk)) (analytic_point q htab test h k hk t ht et)

/-- Ordinary version of the old consumer. The remaining input is finite
    replay on the SAME trees, with the actual moment vector. -/
theorem from_legacy {i : Fin 35} (q : CertDisc.LocalBox (box i))
    {D : TableArray ℤ} (htab : TableTest D) {α : Type} {trees : Panels → Branch α}
    (test : ControlTest q D trees) {x β v : ℝ} (h : CertSign.InBox (box i) x β)
    (hp : (2-β)*x+β ≤ 1) (hv : UnitPt v) {n : ℝ → ℝ} (hn : Density n)
    (hm : Integrable (fun t => n t*t^2))
    (replay : packedPanels (R7Support.vec n β) trees) :
    P (box i) x β v 19 < 0 ∧ P (box i) x β v 20 < 0 ∧
    (∑ j ∈ range 19, P (box i) x β v j * R7Support.vec n β j) ≤ -(1/2^28) := by
  have hd := CertSign.domain i i.isLt h
  obtain ⟨⟨lx,xh⟩,⟨ab,bb⟩⟩ := (CertDisc.mem q).mpr h
  exact Unified.Theory06.cert_dual (R7Support.bounds hn hm hd.2.1 hd.2.2)
    (density_rows n β).2.2 hv hd.1.1 hd.2.2 hp lx xh ab bb
    (fun hclip => (physical_sign i h hv hclip).2)
    (physical_fifth (box i) x β v) (missing_labels (box i) x β v)
    (local_tests q htab test h replay)

/-- The current record alone already gives the analytic pointwise
    majorant, independently of any conversion to a packed integer row. -/
theorem record_analytic_point (r : L18Finite.JointRecord) (i : Fin 35)
    {x β v : ℝ} (h : CertSign.InBox (box i) x β)
    (k : ℕ) (hk : k < 56) (t : ℝ) (ht : UnitPt t)
    (e : mix t (Unified.Theory06.edge k) (Unified.Theory06.edge (k+1)) = v) :
    let q := (r.boxes i).localBox
    atPoint (P (box i) x β v) t x β q.U.lo q.U.hi q.V.lo q.V.hi
      (tree ((r.boxes i).trees (panelOf k hk))) :=
  analytic_point (r.boxes i).localBox r.tablePass (r.boxes i).controls h k hk t ht e

#print axioms of_direct
#print axioms analytic_point
#print axioms local_tests
#print axioms from_legacy
#print axioms record_analytic_point
end V19Row
