import L18A21Reduce

noncomputable section
namespace L18Link19
open Joint104
open CertTree CertOrdered CertAmp CertStream CertConversion CertLiteral CertPaper
open Unified.Theory06 SHEUnified.R1
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

theorem consumer104 (bundle : Application ∧ MatrixPass V19Receipt.table)
    (catalog : Direct.CatalogRest) (shift : Direct.TangentRows)
    (hz : ∀ i : Fin 35, ZeroInputs (origin i))
    (hp : ∀ i : Fin 35, PositiveInputs (origin i)) : EndGoal :=
  finish_apply bundle.1 ⟨bundle.2, Direct.old_rows (plain_rows catalog) shift,localBox21,
    fun i _ => link_controls i (origin i) (same_M i)
      (stamped_bounds (origin i) (hz i) (hp i))⟩

theorem same_stream_path (table : MatrixPass V19Receipt.table)
    (catalog : Direct.CatalogRest) (shift : Direct.TangentRows)
    (hz : ∀ i : Fin 35, ZeroInputs (origin i))
    (hp : ∀ i : Fin 35, PositiveInputs (origin i)) : EndGoal :=
  consumer104 ⟨staged104,table⟩ catalog shift hz hp

#print axioms consumer104
#print axioms same_stream_path
end L18Link19
end
