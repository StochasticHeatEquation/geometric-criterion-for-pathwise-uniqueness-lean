import V19Packed
import V19Local

noncomputable section
open Unified.Theory06 Unified.Local19
open CertBoxes CertConversion CertLiteral SHEUnified.R1 SHEUnified.Group24
open CertOrdered CertPaper CertAmp MeasureTheory Finset CertTree
open Unified.Theory07 (Density)
open Unified.Theory07.Grid (actualY)
namespace V19Row
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open L29Rows (IntegerRow)
open L29Dual (Valid P)
open L18Finite (GroupData Nodes EndData Contents)
variable {D : List L29Dual.Band} {base : List IntegerRow}
  {n : ℝ → ℝ} {β : ℝ}

/-- Integer alignment on the actual declared terminal group only. -/
def groupWords {m A} (g : GroupData D base m A) : Prop :=
  ∀ k i j, lineWords (g.payload k i j)

def nodeWords : {A : Tensor} → {ts : List Token} → Nodes D base A ts → Prop
  | _,_,.full g => groupWords g
  | _,_,.chord g => groupWords g
  | _,_,.split l r => nodeWords l ∧ nodeWords r

def endWords : {A : Tensor} → {ts : List Token} → EndData D base A ts → Prop
  | _,_,.maximum _ l => lineWords l
  | _,_,.other ns => nodeWords ns

def branchWords : (t : Branch Token) → Contents D base t → Prop
  | .panel _ _,g => endWords g
  | .split _ l r,g => branchWords l g.1 ∧ branchWords r g.2

/-- The only additional assertion used to recover the stronger historical
    packed consumer from the current weak record. All its fields are finite
    word identifications, without a real parameter or probability input. -/
def recordWords (r : L18Finite.JointRecord) : Prop :=
  ∀ i s, branchWords ((r.boxes i).trees s) ((r.boxes i).payload s)

theorem legacy_group (ok : Valid n β base) {m A}
    (g : GroupData D base m A) (h : groupWords g) :
    Packed.Evidence (R7Support.vec n β) m A := by
  refine ⟨g.drop,g.flag,?_⟩
  intro k hk i hi j hj
  exact legacy_line ok _ (h ⟨k,by omega⟩ ⟨i,by omega⟩ ⟨j,by omega⟩)

theorem legacy_nodes (ok : Valid n β base) {A ts}
    (g : Nodes D base A ts) (h : nodeWords g) :
    Packed.Replay (R7Support.vec n β) A := by
  induction g with
  | full g => exact .full (legacy_group ok g h)
  | chord g => exact .chord (legacy_group ok g h)
  | split l r il ir =>
    rw [nodeWords] at h
    exact .bisect (il h.1) (ir h.2)

theorem legacy_end (ok : Valid n β base) {A ts}
    (g : EndData D base A ts) (h : endWords g) :
    Packed.Replay (R7Support.vec n β) A := by
  cases g with
  | maximum flag l =>
    refine .maximum (r := greatest A) ?_ flag (legacy_line ok l h)
    intro k hk i hi j hj c _
    exact Finset.le_sup' (fun t : Idx => A t.1 t.2.1 t.2.2 c)
      (Finset.mem_univ (⟨k,by omega⟩,⟨i,by omega⟩,⟨j,by omega⟩))
  | other g => exact legacy_nodes ok g h

theorem legacy_branch (ok : Valid n β base) {t : Branch Token}
    (g : Contents D base t) (h : branchWords t g) :
    replayTree (R7Support.vec n β) (tree t) := by
  induction t with
  | panel p a =>
    rw [tree,replayTree]
    exact legacy_end ok g h
  | split d l r il ir =>
    rw [tree,replayTree]
    rw [branchWords] at h
    exact ⟨il g.1 h.1,ir g.2 h.2⟩

theorem packed_panels (r : L18Finite.JointRecord) (words : recordWords r)
    (i : Fin 35) {x : ℝ} (h : CertSign.InBox (box i) x β) (hn : Density n)
    (hm : Integrable (fun t => n t*t^2)) :
    packedPanels (R7Support.vec n β) (r.boxes i).trees := by
  let b := r.boxes i
  obtain ⟨_,ok⟩ := L29Rows.cert_support_exact i.isLt b.base (by
    intro a ha
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ha
    exact L29Rows.to_exact (b.specs k)) hn hm
    (β := β) (by unfold L29Rows.bottom; linarith [h.2.2.1])
    (by unfold L29Rows.top; linarith [h.2.2.2])
  intro s
  exact legacy_branch ok (b.payload s) (words i s)

/-- Exact old LocalTests conclusion at the original record's box endpoints.
    May be used with any panel count after rewriting it to 56. -/
theorem record_local_tests (r : L18Finite.JointRecord) (words : recordWords r)
    (i : Fin 35) {x v : ℝ} (h : CertSign.InBox (box i) x β) (hn : Density n)
    (hm : Integrable (fun t => n t*t^2)) :
    let q := (r.boxes i).localBox
    ∀ k < 56, ∀ t, UnitPt t →
      mix t (Unified.Theory06.edge k) (Unified.Theory06.edge (k+1)) = v →
      LocalTests (R7Support.vec n β) (P (box i) x β v) t x β
        q.U.lo q.U.hi q.V.lo q.V.hi :=
  local_tests (r.boxes i).localBox r.tablePass (r.boxes i).controls h
    (packed_panels r words i h hn hm)

/-- The historical path proves precisely the current DualStatement.
    This proof applies Theory06.cert_dual; no current dual bound is assumed. -/
theorem via_old_local_tests (r : L18Finite.JointRecord) (words : recordWords r) :
    L29Shape.DualStatement := by
  intro i x β v h hp hv n hn hm
  exact from_legacy (r.boxes i).localBox r.tablePass (r.boxes i).controls h hp hv hn hm
    (packed_panels r words i h hn hm)

#print axioms legacy_group
#print axioms legacy_nodes
#print axioms legacy_end
#print axioms legacy_branch
#print axioms packed_panels
#print axioms record_local_tests
#print axioms via_old_local_tests
end V19Row
