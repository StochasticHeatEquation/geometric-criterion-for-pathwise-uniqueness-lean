import L18A21Caps
import L18A21Dispatch
import L18A21RawPos

noncomputable section
namespace L18Link19
open Joint104
open CertTree CertOrdered CertAmp CertStream CertConversion CertLiteral CertPaper
open Unified.Theory06 SHEUnified.R1
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

theorem plain_rows (rest : Direct.CatalogRest) : Direct.PlainRows :=
  Direct.dispatch_rows Direct.all_initial rest

theorem old_to_dual_shape_drift (table : MatrixPass V19Receipt.table)
    (catalog : Direct.CatalogRest) (shift : Direct.TangentRows)
    (hz : ∀ i : Fin 35, ZeroInputs (origin i))
    (hp : ∀ i : Fin 35, PositiveInputs (origin i)) : EndGoal :=
  raw_conclusion table (plain_rows catalog) shift hz hp

theorem old_to_dual (table : MatrixPass V19Receipt.table)
    (catalog : Direct.CatalogRest) (shift : Direct.TangentRows)
    (hz : ∀ i : Fin 35, ZeroInputs (origin i))
    (hp : ∀ i : Fin 35, PositiveInputs (origin i)) : L29Shape.DualStatement :=
  (old_to_dual_shape_drift table catalog shift hz hp).1

#print axioms plain_rows
#print axioms old_to_dual_shape_drift
#print axioms old_to_dual
end L18Link19
end
