import Bridge10
open Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open CertBoxes CertOps CertBatch CertConversion CertStream CertDisc CertTree CertOrdered SHEUnified.R1
noncomputable section
open Initial9 CertPaper CertOrdinary
namespace Guard10
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512

variable {n : ℕ} (hn : n < 35) (q : LocalBox (box n))
def U (i : Fin q.U.n) : Encl (q.U.point i) :=
  CertRoot.panel q.U (ep (Xlo (box n)) 3000000 (by decide) q.ulo) (ep (Xhi (box n)) 3000000 (by decide) q.uhi) i
def V (i : Fin q.V.n) : Encl (q.V.point i) :=
  CertRoot.panel q.V (ep (box n).lo 1000 (by decide) q.vlo) (ep (box n).hi 1000 (by decide) q.vhi) i
theorem u_order : 3 ≤ q.U.n ∧ q.U.n ≤ 16 := ⟨q.minX.1.1,q.minX.1.2.1⟩
theorem v_order : 3 ≤ q.V.n ∧ q.V.n ≤ 16 := ⟨q.minY.1.1,q.minY.1.2.1⟩
include hn in
theorem posU (i : Fin q.U.n) : 0 < (U q i).val.lo := by
  have e : (U q i).val = xp (box n) q.U.n i.val :=
    reduction (Or.inl (u_order q)) i
      (ep (Xlo (box n)) 3000000 (by decide) q.ulo) (ep (Xhi (box n)) 3000000 (by decide) q.uhi)
  rw [e]
  exact (xy hn (u_order q).1 (u_order q).2 i).1
include hn in
theorem boundV (i : Fin q.V.n) : (V q i).val.hi ≤ S := by
  have e : (V q i).val = yp (box n) q.V.n i.val :=
    reduction (Or.inl (v_order q)) i
      (ep (box n).lo 1000 (by decide) q.vlo) (ep (box n).hi 1000 (by decide) q.vhi)
  rw [e]
  exact (xy hn (v_order q).1 (v_order q).2 i).2

def actual (D : TableArray ℤ) (valid : n < 35) : Matrices (box n) q.U q.V D where
  base := rawB (box n)
  deriv := rawD (box n)
  basis := bI
  table := tI D
  card a i := mult (cardinal globalX (U q a.1) xNodes i.1 (x_exact _))
    (cardinal globalBeta (V q a.2) yNodes i.2 (y_exact _))
  coeff a j i := coef (U q a.1) (V q a.2) (posU valid q _)
    (safeScale _ _ (posU valid q _) (boundV valid q _)) j i
  params a i := mult (col q.U (separate _ (.inl (u_order q))) i.1 a.1.val)
    (col q.V (separate _ (.inl (v_order q))) i.2 a.2.val)
  amp r k i := col (positivePanel r) (separate _ (.inr rfl)) i k.val
#print axioms actual
end Guard10
