import Cached10
open Unified.Local19 Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open CertBoxes CertOps CertBatch CertConversion CertStream CertDisc CertTree CertOrdered SHEUnified.R1
noncomputable section
open Initial9 CertPaper CertOrdinary
namespace Guard10
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512

def okI (a : Interval) := decide (0 < a.lo ∨ a.hi < 0)
def atoms (n : ℕ) (a b : Interval) (i : Fin n) := evalI a b n i.val
def un (n : ℕ) := atoms n (point 0) one
def dx (i : Fin 13) := atoms 13 (rat 1 3) (rat 1633 4000) i
def dy (i : Fin 19) := atoms 19 (point 0) (rat 1 2) i
def xp (b : Box) (n i : ℕ) := evalI (rat (Xlo b) 3000000) (rat (Xhi b) 3000000) n i
def yp (b : Box) (n i : ℕ) := evalI (rat b.lo 1000) (rat b.hi 1000) n i
def product {n : ℕ} (p : Fin n → Interval) (i : Fin n) :=
  accumulate (fun j => sub (p i) (p j)) one (other i)
def distinct (n : ℕ) :=
  (List.range n).all (fun i => (List.range n).all (fun j =>
    decide (i = j) || okI (sub (evalI (point 0) one n i) (evalI (point 0) one n j))))
def coords (b : Box) :=
  (List.range 14).all fun k => (List.range (k+3)).all fun i =>
    decide (0 < (xp b (k+3) i).lo ∧ (yp b (k+3) i).hi ≤ S)
theorem order_eq {n : ℕ} (i : Fin n) :
    other i = (List.finRange n).filter (fun j => decide (j ≠ i)) := by
  apply (Finset.univ.erase i).sortedLT_sort.eq_of_mem_iff
  · rw [List.sortedLT_iff_pairwise]
    exact (List.sortedLT_finRange n).pairwise.sublist (List.filter_sublist)
  · simp
def linear {n : ℕ} (p : Fin n → Interval) (i : Fin n) :=
  accumulate (fun j => sub (p i) (p j)) one ((List.finRange n).filter (fun j => decide (j ≠ i)))
theorem prodX : ∀ i, okI (product dx i) = true := by
  have h : ∀ i, okI (linear dx i) = true := by decide +kernel
  simpa only [linear,product,order_eq] using h
theorem prodY : ∀ i, okI (product dy i) = true := by
  have h : ∀ i, okI (linear dy i) = true := by decide +kernel
  simpa only [linear,product,order_eq] using h
theorem split22 : distinct 22 = true := by decide +kernel
theorem units : (List.range 14).all (fun k => distinct (k+3)) = true := by decide +kernel

theorem xy0 : coords (box 0) = true := by decide +kernel
theorem xy1 : coords (box 1) = true := by decide +kernel
theorem xy2 : coords (box 2) = true := by decide +kernel
theorem xy3 : coords (box 3) = true := by decide +kernel
theorem xy4 : coords (box 4) = true := by decide +kernel
theorem xy5 : coords (box 5) = true := by decide +kernel
theorem xy6 : coords (box 6) = true := by decide +kernel
theorem xy7 : coords (box 7) = true := by decide +kernel
theorem xy8 : coords (box 8) = true := by decide +kernel
theorem xy9 : coords (box 9) = true := by decide +kernel
theorem xy10 : coords (box 10) = true := by decide +kernel
theorem xy11 : coords (box 11) = true := by decide +kernel
theorem xy12 : coords (box 12) = true := by decide +kernel
theorem xy13 : coords (box 13) = true := by decide +kernel
theorem xy14 : coords (box 14) = true := by decide +kernel
theorem xy15 : coords (box 15) = true := by decide +kernel
theorem xy16 : coords (box 16) = true := by decide +kernel
theorem xy17 : coords (box 17) = true := by decide +kernel
theorem xy18 : coords (box 18) = true := by decide +kernel
theorem xy19 : coords (box 19) = true := by decide +kernel
theorem xy20 : coords (box 20) = true := by decide +kernel
theorem xy21 : coords (box 21) = true := by decide +kernel
theorem xy22 : coords (box 22) = true := by decide +kernel
theorem xy23 : coords (box 23) = true := by decide +kernel
theorem xy24 : coords (box 24) = true := by decide +kernel
theorem xy25 : coords (box 25) = true := by decide +kernel
theorem xy26 : coords (box 26) = true := by decide +kernel
theorem xy27 : coords (box 27) = true := by decide +kernel
theorem xy28 : coords (box 28) = true := by decide +kernel
theorem xy29 : coords (box 29) = true := by decide +kernel
theorem xy30 : coords (box 30) = true := by decide +kernel
theorem xy31 : coords (box 31) = true := by decide +kernel
theorem xy32 : coords (box 32) = true := by decide +kernel
theorem xy33 : coords (box 33) = true := by decide +kernel
theorem xy34 : coords (box 34) = true := by decide +kernel
theorem checked_box (k : ℕ) (hk : k < 35) : coords (box k) = true := by
  interval_cases k
  · exact xy0
  · exact xy1
  · exact xy2
  · exact xy3
  · exact xy4
  · exact xy5
  · exact xy6
  · exact xy7
  · exact xy8
  · exact xy9
  · exact xy10
  · exact xy11
  · exact xy12
  · exact xy13
  · exact xy14
  · exact xy15
  · exact xy16
  · exact xy17
  · exact xy18
  · exact xy19
  · exact xy20
  · exact xy21
  · exact xy22
  · exact xy23
  · exact xy24
  · exact xy25
  · exact xy26
  · exact xy27
  · exact xy28
  · exact xy29
  · exact xy30
  · exact xy31
  · exact xy32
  · exact xy33
  · exact xy34
theorem xy {k n : ℕ} (hk : k < 35) (hl : 3 ≤ n) (hu : n ≤ 16) (i : Fin n) :
    0 < (xp (box k) n i.val).lo ∧ (yp (box k) n i.val).hi ≤ S := by
  have a := List.all_eq_true.mp (checked_box k hk) (n-3) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at a
  exact of_decide_eq_true (List.all_eq_true.mp a i.val (List.mem_range.mpr i.isLt))
theorem split_unit {n : ℕ} (h : 3 ≤ n ∧ n ≤ 16 ∨ n = 22)
    (i j : Fin n) (hne : i ≠ j) : okI (sub (un n i) (un n j)) = true := by
  have e : distinct n = true := by
    rcases h with ⟨l,u⟩|rfl
    · have g := List.all_eq_true.mp units (n-3) (List.mem_range.mpr (by omega))
      rwa [Nat.sub_add_cancel l] at g
    exact split22
  have r := List.all_eq_true.mp (List.all_eq_true.mp e i.val
    (List.mem_range.mpr i.isLt)) j.val (List.mem_range.mpr j.isLt)
  have hne' : i.val ≠ j.val := fun he => hne (Fin.ext he)
  simpa [hne',un,atoms] using r
#print axioms prodX
#print axioms prodY
#print axioms xy
#print axioms split_unit
end Guard10
