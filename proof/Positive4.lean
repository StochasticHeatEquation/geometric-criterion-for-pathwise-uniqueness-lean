import Assembly4
open CertStream CertConversion Unified.Local19 Finset SHEUnified.R1 CertZero CertBoxes
open Unified.Theory06 CertLiteral CertTree
noncomputable section
namespace CertBatch
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
variable {b : Box} {X Y : Panel} {D : TableArray ℤ}
def addr5 (g : Fin 11) (r : Fin 5) : Fin 55 := ⟨5*g.val+r.val,by omega⟩
def paramRoot (s : Source b X Y D) (g : Fin 11) (r : BK) (j : Fin 15) (a : XY X Y) :
    Datum (convert2 X Y (fun i l => samples b D j (addr g r).1 X Y i l r.2) a.1 a.2) :=
  contracted (f := fun (t : BK × Fin 15) i l => samples b D t.2 (addr g t.1).1 X Y i l t.1.2)
    (fun t u => evaluated s g t.1 u t.2) s.params (r,j) a

def atPositive (s : Source b X Y D) (g : Fin 11) (r : Fin 5) (j : Fin 15)
    (k : Fin 22) (a : XY X Y) :
    Datum (convert3 (positivePanel (addr5 g r)) X Y
      (samples b D j (addr5 g r) X Y) k a.1 a.2) :=
  product (ι := Fin 22)
    (fun t : Fin 5 × Fin 15 × XY X Y => fun l : Fin 22 =>
      paramRoot s g (t.1,l) t.2.1 t.2.2)
    (fun t : Fin 5 × Fin 22 => s.amp (addr5 g t.1) t.2)
    (r,j,a) (r,k)

#print axioms atPositive
end CertBatch
