import GridLists
open CertStream CertTree Unified.Theory06 CertConversion CertBoxes CertDisc CertLiteral Unified.Local19
noncomputable section
namespace CertOrdered
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
variable {α : Type}
inductive Branch (α : Type) where
  | panel (p : Packet) (tail : List α)
  | split (d : Axis) (l r : Branch α)

def tree : Branch α → Tree
  | .panel p _ => .leaf (tensor p)
  | .split d l r => .split d (tree l) (tree r)
def events : Branch α → List (Event α)
  | .panel p a => .panel p :: a.map Event.amp
  | .split d l r => .split d :: events l ++ events r

def check (n m : ℕ) : Net → Branch α → Prop
  | T, .panel p _ => corners n m T p
  | T, .split d l r => check n m (child n m T d false) l ∧ check n m (child n m T d true) r

theorem read {n m T} {b : Branch α} (h : check n m T b) :
    Read (fun _ _ => True) n m T (events b) (tree b) := by
  induction b generalizing T with
  | panel p a => exact .terminal T p a h trivial
  | split d l r il ir =>
    rw [check] at h
    exact .fork T d _ _ _ _ (il h.1) (ir h.2)

variable {n : ℕ} (hn : n < 35) (p : LocalBox (box n)) {T : Net} (b : Branch α)
variable {v x β u w : ℝ} {A : Tensor}
theorem cover (h : CertSign.InBox (box n) x β) :
    ∃ A u w, AtLeaf (tree b) (localPt p.U x) (localPt p.V β) A u w :=
  CertTree.cover _ (unit_mem ((CertDisc.mem p).mpr h).1) (unit_mem ((CertDisc.mem p).mpr h).2)
theorem index : 0 < p.U.n-1 ∧ 0 < p.V.n-1 := by
  have h : 3 ≤ p.U.n := p.minX.1.1
  have g : 3 ≤ p.V.n := p.minY.1.1
  omega
include hn in
theorem positive {D : TableArray ℤ} {g : CertGrid.Inputs} (test : CertGrid.test g D)
    (r : Fin 55) (h : CertSign.InBox (box n) x β) (hv : v ∈ (positivePanel r).interval)
    (leaf : AtLeaf (tree b) (localPt p.U x) (localPt p.V β) A u w)
    (ok : check (p.U.n-1) (p.V.n-1) T b)
    (hs : ∀ j < 15, Rounded p.U p.V (M (box n)) 0 j T
      (convert3 (positivePanel r) p.U p.V (samples (box n) D j r p.U p.V))) :
    ∀ j < 15, CertStream.row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤
      poly A (localPt (positivePanel r) v) u w j / 2^38 :=
  fun j hj => CertStream.positive n hn hj (close hn p j hj) (CertGrid.pass g test) r
    ((CertDisc.mem p).mpr h).1 ((CertDisc.mem p).mpr h).2 hv (index p).1 (index p).2 leaf
    (read ok) (hs j hj)

include hn in
theorem zero (h : CertSign.InBox (box n) x β) (hv : 0 ≤ v) (hu : v ≤ 1/2^30)
    (leaf : AtLeaf (tree b) (localPt p.U x) (localPt p.V β) A u w)
    (ok : check (p.U.n-1) (p.V.n-1) T b)
    (hs : ∀ j < 15, Rounded p.U p.V (M (box n)) (allowance (box n) j) j T
      (fun _ => convert2 p.U p.V
        (fun a l => CertStream.row (box n) j 0 (p.U.point a) (p.V.point l)))) :
    ∀ j < 15, CertStream.row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤
      poly A (v*2^30) u w j / 2^38 :=
  fun j hj => CertStream.zero n hn hj (close hn p j hj)
    ((CertDisc.mem p).mpr h).1 ((CertDisc.mem p).mpr h).2 hv hu (index p).1 (index p).2 leaf
    (read ok) (hs j hj)
#print axioms read
#print axioms positive
#print axioms zero
end CertOrdered
