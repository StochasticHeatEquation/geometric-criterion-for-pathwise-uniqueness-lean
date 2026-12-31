import Construct10
open Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open CertBoxes CertOps CertBatch CertConversion CertStream CertDisc CertTree CertOrdered SHEUnified.R1
noncomputable section
open Initial9 CertPaper CertOrdinary
namespace Guard10
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512

variable {α : Type}
def scan (n m : ℕ) : List (Event α) → List Net → Prop
  | [],s => s = []
  | .amp _ :: rest,s => scan n m rest s
  | .panel _ :: _,[] => False
  | .panel p :: rest,T :: s => corners n m T p ∧ scan n m rest s
  | .split _ :: _,[] => False
  | .split d :: rest,T :: s =>
    scan n m rest (child n m T d false :: child n m T d true :: s)

theorem payload (n m : ℕ) (a : List α) (t : List (Event α)) (s : List Net) :
    scan n m (a.map Event.amp ++ t) s ↔ scan n m t s := by
  induction a with
  | nil => simp
  | cons v a ih => simp only [List.map_cons,List.cons_append,scan,ih]

theorem prefix_scan (n m : ℕ) (b : Branch α) (T : Net) (s : List Net) (t : List (Event α)) :
    scan n m (events b ++ t) (T::s) ↔ check n m T b ∧ scan n m t s := by
  induction b generalizing T s t with
  | panel p a => simp only [events,List.cons_append,scan,check,payload]
  | split d l r il ir =>
    simp only [events,List.cons_append,List.append_assoc,scan,il,ir,check,and_assoc]

theorem complete_scan (n m : ℕ) (b : Branch α) (T : Net) :
    scan n m (events b) [T] ↔ check n m T b := by
  simpa only [List.append_nil,scan,eq_self,and_true] using prefix_scan n m b T [] []

theorem control_of_scan {n : ℕ} (hn : n < 35) (q : LocalBox (box n))
    (D : TableArray ℤ) (trees : Panels → Branch α)
    (zero : scan (q.U.n-1) (q.V.n-1) (events (trees none))
      [root0 (fromMatrices (actual q D hn))])
    (pos : ∀ g r, scan (q.U.n-1) (q.V.n-1) (events (trees (some (addr5 g r))))
      [root (fromMatrices (actual q D hn)) g r]) :
    ControlTest q D trees :=
  ⟨actual q D hn,(complete_scan _ _ _ _).mp zero,
    fun g r => (complete_scan _ _ _ _).mp (pos g r)⟩
#print axioms prefix_scan
#print axioms control_of_scan
end Guard10
