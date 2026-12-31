import Weight9
open Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open CertBoxes CertOps CertBatch CertConversion CertStream CertDisc CertTree CertOrdered SHEUnified.R1
noncomputable section
namespace Initial9
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
set_option exponentiation.threshold 512

open CertPaper
def edgeQ (j : ℕ) : ℚ :=
  if j < 50 then (3/2 : ℚ) ^ j / 2 ^ 30 else 1/2 + (j - 50 : ℕ) / (10 : ℚ)
def edgeI (j : ℕ) : Encl (edge j) := by
  have h : (edgeQ j : ℝ) = edge j := by
    unfold edgeQ edge
    split <;> push_cast <;> rfl
  rw [← h]
  exact qr _
def vI (r : AK) : Encl (valAt r) :=
  CertRoot.panel (positivePanel r.1) (edgeI r.1.val) (edgeI (r.1.val+1)) r.2
def bI (r : AK) (i : Fin 20) : Encl (b19 r i) :=
  mult (mult (nn (Nat.choose 19 i.val)) (power (vI r) i.val))
    (power (minus e1 (vI r)) (19-i.val))
def dyad (z : ℤ) : Encl ((z:ℝ)/2^50) := by
  have h := divInt_mem (point_mem z) (show (0:ℤ) < 2^50 from by decide)
  rw [Int.cast_pow,Int.cast_ofNat] at h
  exact ⟨_,h⟩
def tI (D : TableArray ℤ) (r : AK) (i : Fin 20) (a : XY globalX globalBeta) :
    Encl (tableVal D r i a.1 a.2) := by
  exact dyad (D r.1 r.2 a.1 a.2 i)
def gx (j : Fin globalX.n) : Encl (globalX.point j) :=
  CertRoot.panel globalX (by simpa [globalX] using qr (1/3))
    (by simpa [globalX] using qr (1633/4000)) j
def gy (j : Fin globalBeta.n) : Encl (globalBeta.point j) :=
  CertRoot.panel globalBeta e0 (by simpa [globalBeta] using qr (1/2)) j

variable {b : Box} (p : LocalBox b)
def lx (j : Fin p.U.n) : Encl (p.U.point j) :=
  CertRoot.panel p.U (by rw [p.ulo];simpa using qr ((Xlo b:ℚ)/3000000))
    (by rw [p.uhi];simpa using qr ((Xhi b:ℚ)/3000000)) j
def ly (j : Fin p.V.n) : Encl (p.V.point j) :=
  CertRoot.panel p.V (by rw [p.vlo];simpa using qr ((b.lo:ℚ)/1000))
    (by rw [p.vhi];simpa using qr ((b.hi:ℚ)/1000)) j

structure Checks (p : LocalBox b) : Prop where
  x : ∀ i, safe (factors globalX (gx i) gx i)
  y : ∀ i, safe (factors globalBeta (gy i) gy i)
  u : sep p.U
  v : sep p.V
  amp : ∀ r, sep (positivePanel r)
  pos : ∀ i, 0 < (lx p i).val.lo
  den : ∀ i j, safe (mult two (scale (lx p i) (ly p j)))

def initial (D : TableArray ℤ) (h : Checks p) : Matrices b p.U p.V D where
  base := rawB b
  deriv := rawD b
  basis := bI
  table := tI D
  card a i := mult (cardinal globalX (lx p a.1) gx i.1 (h.x _))
    (cardinal globalBeta (ly p a.2) gy i.2 (h.y _))
  coeff a j i := coef (lx p a.1) (ly p a.2) (h.pos _) (h.den _ _) j i
  params a i := mult (col p.U h.u i.1 a.1.val) (col p.V h.v i.2 a.2.val)
  amp r k i := col (positivePanel r) (h.amp r) i k.val

theorem link {n : ℕ} (q : LocalBox (box n)) {α : Type}
    (D : TableArray ℤ) (h : Checks q) (trees : Panels → Branch α)
    (zero : check (q.U.n-1) (q.V.n-1) (root0 (fromMatrices (initial q D h))) (trees none))
    (pos : ∀ g r, check (q.U.n-1) (q.V.n-1) (root (fromMatrices (initial q D h)) g r)
      (trees (some (addr5 g r)))) : ControlTest q D trees := ⟨initial q D h,zero,pos⟩
end Initial9
