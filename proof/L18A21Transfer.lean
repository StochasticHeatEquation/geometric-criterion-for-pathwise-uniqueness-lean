import L35Box
import L18A21Record
import L18A21Connect

noncomputable section
namespace L18Link19
open Joint104
open CertTree CertOrdered CertAmp CertStream CertConversion CertLiteral CertPaper
open Unified.Theory06 SHEUnified.R1
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

open CertBoxes CertZero CertBatch CertDisc
open Old104Geometry Unified.Local19

def majorant (i : Fin 35) (q : Panels) (T : Net) : Prop :=
  let g := localBox21 i
  match q with
  | none => ∀ j < 15, CertApply.Upper g.U g.V (M (box i)) (allowance (box i) j) j T
      (fun _ => convert2 g.U g.V
        (fun a l => CertStream.row (box i) j 0 (g.U.point a) (g.V.point l)))
  | some r => ∀ j < 15, CertApply.Upper g.U g.V (M (box i)) 0 j T
      (convert3 (positivePanel r) g.U g.V
        (samples (box i) V19Receipt.table j r g.U g.V))

theorem link_controls (i : Fin 35) (o : Origin i)
    (mass : M (box i) = (o.r.m:ℝ)/o.r.q)
    (bound : ∀ q T, ComesFrom o q T → majorant i q T) :
    Old104Semantic.ScalarRootTests (localBox21 i) V19Receipt.table (treeFor (datum i)) := by
  have g := Old104Geometry.atBox (localBox21 i) o.hr o.hb mass
  have one (q : Panels) : ∃ T, check ((localBox21 i).U.n-1) ((localBox21 i).V.n-1)
      T (treeFor (datum i) q) ∧ majorant i q T := by
    obtain ⟨T,src,ok⟩ := ordered_packets o q
    rw [g.nx,g.nb]
    exact ⟨T,ok,bound q T src⟩
  exact ⟨one none,fun r => one (some r)⟩

theorem certified_conclusion (table : MatrixPass V19Receipt.table)
    (plain : Direct.PlainRows) (shift : Direct.TangentRows)
    (mass : ∀ i : Fin 35, M (box i) = ((origin i).r.m:ℝ)/(origin i).r.q)
    (bound : ∀ i q T, ComesFrom (origin i) q T → majorant i q T) : EndGoal :=
  close_same_record table plain shift
    (fun i => link_controls i (origin i) (mass i) (bound i))

theorem exact_dual (table : MatrixPass V19Receipt.table)
    (plain : Direct.PlainRows) (shift : Direct.TangentRows)
    (mass : ∀ i : Fin 35, M (box i) = ((origin i).r.m:ℝ)/(origin i).r.q)
    (bound : ∀ i q T, ComesFrom (origin i) q T → majorant i q T) :
    L29Shape.DualStatement :=
  (certified_conclusion table plain shift mass bound).1

#print axioms link_controls
#print axioms certified_conclusion
#print axioms exact_dual
end L18Link19
end
