import L18A21Angles
import L18A21Use
import L18A21Stage

noncomputable section
namespace L18Link19
open Joint104
open CertTree CertOrdered CertAmp CertStream CertConversion CertLiteral CertPaper
open Unified.Theory06 SHEUnified.R1
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024


theorem analytic_replay (plain : Direct.PlainRows) (shift : Direct.TangentRows)
    (i : Fin 35) {x β : ℝ} (h : CertSign.InBox (CertBoxes.box i) x β)
    {n : ℝ → ℝ} (hn : Unified.Theory07.Density n)
    (hm : MeasureTheory.Integrable (fun t => n t*t^2)) :
    V19Row.packedPanels (SHEUnified.Group24.R7Support.vec n β)
      (treeFor (decodedBox streams_direct i)) :=
  frozen_replay (Direct.old_rows plain shift) i h hn hm

theorem close_same_record
    (table : MatrixPass V19Receipt.table)
    (plain : Direct.PlainRows) (shift : Direct.TangentRows)
    (control : ∀ i, Old104Semantic.ScalarRootTests (localBox21 i) V19Receipt.table
      (treeFor (decodedBox streams_direct i))) : EndGoal :=
  finish_apply staged104 ⟨table,Direct.old_rows plain shift,localBox21,fun i _ => control i⟩

#print axioms analytic_replay
#print axioms close_same_record
end L18Link19
end
