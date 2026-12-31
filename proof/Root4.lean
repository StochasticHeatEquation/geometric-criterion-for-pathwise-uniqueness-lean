import Build4
import Eval4
import Positive4
open CertStream CertConversion Unified.Local19 Finset SHEUnified.R1 CertZero CertBoxes
open Unified.Theory06 CertLiteral CertTree CertDisc CertOrdered
noncomputable section
namespace CertBatch
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
variable {b : Box} {X Y : Panel} {D : TableArray ℤ}
def f0 (b : Box) (X Y : Panel) : Family := fun j _ =>
  convert2 X Y (fun i l => CertStream.row b j 0 (X.point i) (Y.point l))
def fp (b : Box) (D : TableArray ℤ) (X Y : Panel) (r : Fin 55) : Family := fun j =>
  convert3 (positivePanel r) X Y (samples b D j r X Y)
def root0 (s : Source b X Y D) := build X Y (M b) (allowance b) (f0 b X Y)
  (fun j _ a => atZero s j a)
def root (s : Source b X Y D) (g : Fin 11) (r : Fin 5) := build X Y (M b)
  (fun _ => 0) (fp b D X Y (addr5 g r)) (atPositive s g r)

variable {n : ℕ} (hn : n < 35) (p : LocalBox (box n))
variable {α : Type} (t : Branch α) (s : Source (box n) p.U p.V D)
variable {v x β u w : ℝ} {A : Tensor}
include hn in
theorem zero_pass (h : CertSign.InBox (box n) x β) (hv : 0 ≤ v) (hu : v ≤ 1/2^30)
    (leaf : AtLeaf (tree t) (localPt p.U x) (localPt p.V β) A u w)
    (ok : check (p.U.n-1) (p.V.n-1) (root0 s) t) :
    ∀ j < 15, CertStream.row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤
      poly A (v*2^30) u w j / 2^38 :=
  CertOrdered.zero hn p t h hv hu leaf ok
    (build_ok p.U p.V (M (box n)) (allowance (box n)) (f0 (box n) p.U p.V)
      (fun j _ a => atZero s j a))

include hn in
theorem pos_pass {a : CertGrid.Inputs} (test : CertGrid.test a D)
    (g : Fin 11) (r : Fin 5) (h : CertSign.InBox (box n) x β)
    (hv : v ∈ (positivePanel (addr5 g r)).interval)
    (leaf : AtLeaf (tree t) (localPt p.U x) (localPt p.V β) A u w)
    (ok : check (p.U.n-1) (p.V.n-1) (root s g r) t) :
    ∀ j < 15, CertStream.row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤
      poly A (localPt (positivePanel (addr5 g r)) v) u w j / 2^38 :=
  CertOrdered.positive hn p t test (addr5 g r) h hv leaf ok
    (build_ok p.U p.V (M (box n)) (fun _ => 0) (fp (box n) D p.U p.V (addr5 g r))
      (atPositive s g r))
theorem all55 (i : Fin 55) : ∃ g r, addr5 g r = i :=
  ⟨⟨i.val/5,by omega⟩,⟨i.val%5,by omega⟩,Fin.ext (by simp [addr5,Nat.div_add_mod])⟩
#print axioms all55
#print axioms zero_pass
#print axioms pos_pass
end CertBatch
