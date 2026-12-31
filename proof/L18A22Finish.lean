import L18A22Unique

noncomputable section
namespace L18Link19.Delivery
open Joint104 SHEUnified.R1
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

open CertPaper CertOrdered CertAmp CertTree CertConversion CertBoxes
open MeasureTheory Unified.Theory07 SHEUnified.Group24 Unified.Theory06
open L29Dual (P)

def JointPanel (i : Fin 35) (q : Panels) : Prop :=
  Direct.actualPanel (datum i) q (treeFor (datum i) q) ∧
  Nonempty (L29Dual.Contents (bands19 streams_direct) (base (datum i))
    (treeFor (datum i) q)) ∧
  ∃ T, ComesFrom (origin i) q T ∧
    check ((localBox21 i).U.n-1) ((localBox21 i).V.n-1) T (treeFor (datum i) q) ∧
    majorant i q T

theorem joint_panel (a : Evidence) (C : ScalarControls) (h : Inputs)
    (i : Fin 35) (q : Panels) : JointPanel i q := by
  refine ⟨addresses (a.streams _ (in_payload a i)) q,
    literal_contents a (in_payload a i) q,?_⟩
  obtain ⟨o,eq⟩ := from_record (i:=i) (C.controls _ _ (decoded_at a i))
  obtain ⟨T,src,ok⟩ := ordered_packets o q
  obtain ⟨hx,hy,_⟩ := locked_adjust o
  obtain ⟨hz,hp⟩ := inputs_at h o
  rw [← eq,hx,hy]
  exact ⟨T,src,ok,stamped_bounds o hz (amplitude_complete o hp) q T src⟩

def LocalAt (i : Fin 35) : Prop :=
  ∀ {x β v : ℝ}, CertSign.InBox (box i) x β → ∀ {n : ℝ → ℝ}, Density n →
    Integrable (fun t => n t*t^2) → ∀ k < 56, ∀ t, UnitPt t →
    mix t (Unified.Theory06.edge k) (Unified.Theory06.edge (k+1)) = v →
    LocalTests (R7Support.vec n β) (P (box i) x β v) t x β
      (localBox21 i).U.lo (localBox21 i).U.hi (localBox21 i).V.lo (localBox21 i).V.hi

structure Full : Prop where
  matrix : MatrixPass V19Receipt.table
  panel : ∀ i q, JointPanel i q
  tests : ∀ i, LocalAt i
  conclusion : EndGoal

theorem recover (a : Evidence) (S : Support) (C : ScalarControls)
    (table : MatrixPass V19Receipt.table) (h : Inputs) : Full := by
  let g : Direct.Producers a :=
    ⟨table,Direct.old_rows (plain_rows h.catalog) h.tangent,localBox21,controls h⟩
  refine ⟨table,joint_panel a C h,?_,Direct.old_package a S C g⟩
  intro i x β v hx n hn hm
  have t := Direct.semantic_local_tests a S C g i (v:=v) hx hn hm
  rw [a.dimensions.2.2 _ (in_payload a i)] at t
  exact t

theorem finish (b : Application ∧ MatrixPass V19Receipt.table) :
    Inputs → Full :=
  fun h => b.1 (fun _ => Unit) Full (fun a S C _ => recover a S C b.2 h) ()

theorem narrow (table : MatrixPass V19Receipt.table) :
    Inputs → Full := finish ⟨staged104,table⟩

#print Inputs
#print EndGoal
#check @finish

#print axioms joint_panel
#print axioms recover
#print axioms finish
#print axioms narrow
end L18Link19.Delivery
end
