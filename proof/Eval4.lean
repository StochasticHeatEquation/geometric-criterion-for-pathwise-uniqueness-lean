import Init4
open CertStream CertConversion Unified.Local19 Finset SHEUnified.R1 CertZero CertBoxes
open Unified.Theory06 CertLiteral CertTree
noncomputable section
namespace CertBatch
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
variable {b : Box} {X Y : Panel} {D : TableArray ℤ}
def constantRow (s : Source b X Y D) (j : Fin 15) (a : XY X Y) :
    Datum (CertStream.row b j 0 (X.point a.1) (Y.point a.2)) := by
  refine reindex ?_ (product
    (fun (_ : Unit) (q : Q) => s.base q 0) (s.coeff a) () j)
  unfold CertStream.row
  rw [← rowDot (fields (B b) (d b)) j]
  apply sum_congr rfl
  intro q _
  exact congrArg (· * _) (zeroField b q _ _)

def atZero (s : Source b X Y D) (j : Fin 15) (a : XY X Y) :
    Datum (convert2 X Y (fun i l => CertStream.row b j 0 (X.point i) (Y.point l)) a.1 a.2) :=
  contracted (f := fun (j : Fin 15) i l => CertStream.row b j 0 (X.point i) (Y.point l))
    (constantRow s) s.params j a

end CertBatch
