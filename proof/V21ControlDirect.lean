import All11
open Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open CertBoxes CertOps CertBatch CertConversion CertStream CertDisc CertTree CertOrdered SHEUnified.R1
open CertPaper Unified.Theory06 Initial9 Guard10
noncomputable section
namespace V21Literal
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512
set_option pp.fullNames true

def directL : Encl (17/25) :=
  ⟨divInt (point 17) 25, by
    have h := divInt_mem (point_mem 17) (show (0:ℤ) < 25 from by decide)
    norm_num at h
    exact h⟩
def directEll : Encl (119/100) :=
  ⟨divInt (point 119) 100, by
    have h := divInt_mem (point_mem 119) (show (0:ℤ) < 100 from by decide)
    norm_num at h
    exact h⟩

def packedDirect {Z D A K P H : ℝ} {F : ℕ → ℝ}
    (z : Encl Z) (d : Encl D) (a : Encl A) (k : Encl K) (p : Encl P)
    (α : Encl H) (f : ∀ i, Encl (F i)) (hd : safe (mult two d)) (j : Fin 15) :
    Encl (CertRows.P Z D A K P H F j.val) := by
  match j with
  | 0 => exact (plus (plus (plus (mult (mult z a) (f 0)) (mult (mult (mult z k) d) (f 5))) (mult (ratio z two halfSafe) (f 1))) (mult (ratio z two halfSafe) (f 2)))
  | 1 => exact (plus (plus (plus (mult (mult (mult z directL) d) (f 9)) (mult (mult (mult z directL) (power d 2)) (f 10))) (mult (opp (mult (mult z directL) d)) (f 11))) (mult (mult (mult (mult z directL) α) p) (f 12)))
  | 2 => exact (plus (mult (opp (ratio (power z 2) (mult two d) hd)) (f 1)) (mult (opp (ratio (power z 2) (mult two d) hd)) (f 2)))
  | 3 => exact (plus (plus (mult (opp (ratio (power z 2) (mult two d) hd)) (f 1)) (mult (opp (ratio (power z 2) (mult two d) hd)) (f 2))) (mult (opp (ratio (power z 2) two halfSafe)) (f 6)))
  | 4 => exact (mult (opp (mult (mult two d) directEll)) (f 3))
  | 5 => exact (plus (mult (plus (mult z a) (mult d (power directEll 2))) (f 3)) (mult (mult (mult z k) d) (f 7)))
  | 6 => exact (plus (plus (mult (mult (mult (mult z directL) α) p) (f 12)) (mult (opp (mult (mult (mult z directL) (plus α p)) d)) (f 13))) (mult (mult (mult z directL) (power d 2)) (f 14)))
  | 7 => exact (plus (mult (opp (mult (mult (mult (mult two z) directL) α) p)) (f 12)) (mult (mult (mult (mult (mult two z) directL) α) d) (f 13)))
  | 8 => exact (plus (mult (minus (mult z a) (ratio d two halfSafe)) (f 4)) (mult (mult (mult z k) d) (f 8)))
  | 9 => exact (plus (mult (opp (mult (mult (mult z directL) p) d)) (f 15)) (mult (mult (mult z directL) (power d 2)) (f 16)))
  | 10 => exact (mult (ratio (plus z d) two halfSafe) (f 4))
  | 11 => exact (mult (mult (mult (mult z directL) α) d) (f 15))
  | 12 => exact (mult (ratio z two halfSafe) (f 3))
  | 13 => exact (mult (opp e1) (f 0))
  | 14 => exact (plus (mult (opp e1) (f 0)) (mult (opp e1) (f 4)))
def deltaDirect (i l : ℕ) : Encl (if l=i then 1 else 0) := by
  split
  · exact e1
  · exact e0
def coefDirect {x y : ℝ} (a : Encl x) (b : Encl y)
    (hx : 0 < a.val.lo) (hd : safe (mult two (scale a b))) (j : Fin 15) (i : Q) :
    Encl (w j x y i) :=
  packedDirect (F := fun l => if l=key i then 1 else 0) (minus e1 b) (scale a b) (shapeE a hx)
    (ratio (minus (ratio e1 a (.inl hx)) e1) two halfSafe) (plus (scale a b) b)
    (plus e1 (plus (scale a b) b)) (deltaDirect (key i)) hd j

variable {n : ℕ} (q : LocalBox (box n)) {α : Type}
def matDirect (D : TableArray ℤ) (valid : n < 35) : Matrices (box n) q.U q.V D :=
  { Guard10.actual q D valid with
    coeff := fun a j i => coefDirect (Guard10.U q a.1) (Guard10.V q a.2) (posU valid q _)
      (safeScale _ _ (posU valid q _) (boundV valid q _)) j i }

def passDirect (valid : n < 35) (D : TableArray ℤ) (trees : Panels → Branch α) :=
  let a := fromMatrices (matDirect q D valid)
  check (q.U.n-1) (q.V.n-1) (root0 a) (trees none) ∧
  ∀ g r, check (q.U.n-1) (q.V.n-1) (root a g r) (trees (some (addr5 g r)))

theorem direct_closed {n : ℕ} (hn : n < 35) (q : LocalBox (box n)) {D : TableArray ℤ}
    {a : CertGrid.Inputs} (ha : CertGrid.test a D) {α : Type} (trees : Panels → Branch α)
    (zero : Guard10.scan (q.U.n-1) (q.V.n-1) (events (trees none))
        [root0 (fromMatrices (matDirect q D hn))])
    (pos : ∀ g r, Guard10.scan (q.U.n-1) (q.V.n-1) (events (trees (some (addr5 g r))))
        [root (fromMatrices (matDirect q D hn)) g r])
    {x β : ℝ} (hx : x ∈ q.U.interval) (hb : β ∈ q.V.interval)
    (s : Panels) {v : ℝ} (hv : v ∈ rangeV s) :
    (∃ A u z, AtLeaf (tree (trees s)) (localPt q.U x) (localPt q.V β) A u z) ∧
    ∀ A u z, AtLeaf (tree (trees s)) (localPt q.U x) (localPt q.V β) A u z →
      ∀ j : Fin 15, CertStream.row (box n) j.val v x β + (if j.val = 0 then 1/2^28 else 0) ≤
        Unified.Theory06.poly A (unitV s v) u z j.val / 2^38 := by
  have h : passDirect q hn D trees :=
    ⟨(Guard10.complete_scan _ _ _ _).mp zero,fun g r => (Guard10.complete_scan _ _ _ _).mp (pos g r)⟩
  obtain ⟨h1,h2⟩ := CertPaper.controls hn q (D:=D) ⟨a,ha⟩ trees ⟨matDirect q D hn,h⟩
    ((CertDisc.mem q).mp ⟨hx,hb⟩) s hv
  exact ⟨h1,fun A u z leaf j => h2 A u z leaf j.val j.isLt⟩



section
variable {n : ℕ} (hn : n < 35) (q : LocalBox (box n))
variable {D : TableArray ℤ} {α : Type}

theorem all_direct_controls (ht : TableTest D) (trees : Panels → Branch α)
    (hc : passDirect q hn D trees)
    {x β : ℝ} (h : CertSign.InBox (box n) x β) (s : Panels) {v : ℝ} (hv : v ∈ rangeV s) :
    (∃ A u z, AtLeaf (tree (trees s)) (localPt q.U x) (localPt q.V β) A u z) ∧
    ∀ A u z, AtLeaf (tree (trees s)) (localPt q.U x) (localPt q.V β) A u z →
      ∀ j < 15, CertStream.row (box n) j v x β + (if j = 0 then 1/2^28 else 0) ≤
        Unified.Theory06.poly A (unitV s v) u z j / 2^38 :=
  CertPaper.controls hn q ht trees ⟨matDirect q D hn,hc⟩ h s hv


end
end V21Literal
