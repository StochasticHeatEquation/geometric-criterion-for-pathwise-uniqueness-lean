import Root4
open CertStream CertConversion Unified.Local19 Finset SHEUnified.R1 CertZero CertBoxes CertOps
noncomputable section
namespace CertBatch
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
variable {b : Box} {X Y : Panel} {D : TableArray ℤ}

structure Matrices (b : Box) (X Y : Panel) (D : TableArray ℤ) where
  base : ∀ (q : Q) (i : Fin 20), Encl (B b (key q) i.val)
  deriv : ∀ (q : Fin 9) (i : Fin 20), Encl (d b q.val i.val)
  basis : ∀ r i, Encl (b19 r i)
  table : ∀ r i (a : XY globalX globalBeta), Encl (tableVal D r i a.1 a.2)
  card : ∀ (a : XY X Y) i, Encl (cards globalX globalBeta i (X.point a.1) (Y.point a.2))
  coeff : ∀ (a : XY X Y) (j : Fin 15) i, Encl (w j (X.point a.1) (Y.point a.2) i)
  params : ∀ a i, Encl (parameter X Y a i)
  amp : ∀ (r : Fin 55) (k i : Fin 22),
    Encl (column (unit (positivePanel r)) i k.val)



def fromMatrices (a : Matrices b X Y D) : Source b X Y D where
  base q i := inputs (fun t : Q × Fin 20 => a.base t.1 t.2) (q,i)
  deriv q i := inputs (fun t : Fin 9 × Fin 20 => a.deriv t.1 t.2) (q,i)
  basis r i := inputs (fun t : AK × Fin 20 => a.basis t.1 t.2) (r,i)
  table r i j := inputs (fun t : AK × Fin 20 × XY globalX globalBeta =>
    a.table t.1 t.2.1 t.2.2) (r,i,j)
  card u i := inputs (fun t : XY X Y × XY globalX globalBeta => a.card t.1 t.2) (u,i)
  coeff u j i := inputs (fun t : Fin 15 × Q => a.coeff u t.1 t.2) (j,i)
  params u i := inputs (fun t : XY X Y × XY X Y => a.params t.1 t.2) (u,i)
  amp r k i := inputs (fun t : Fin 22 × Fin 22 => a.amp r t.1 t.2) (k,i)

def endpointExample (b : Box) (X Y : Panel) (D : TableArray ℤ) : Source b X Y D :=
  fromMatrices ⟨fun _ _ => CertRoot.rounded _,fun _ _ => CertRoot.rounded _,
    fun _ _ => CertRoot.rounded _,fun _ _ _ => CertRoot.rounded _,
    fun _ _ => CertRoot.rounded _,fun _ _ _ => CertRoot.rounded _,
    fun _ _ => CertRoot.rounded _,fun _ _ _ => CertRoot.rounded _⟩
#print axioms fromMatrices
#print axioms endpointExample
end CertBatch
