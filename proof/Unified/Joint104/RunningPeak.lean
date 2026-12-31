import Unified.Joint104.RowMeasure

namespace Joint104.Literal.ControlPack
open Control

/-- Retain the old maximum if the packed comparison certifies every slot.
Otherwise evaluate each slot and update with the actual maximum. -/
def includeWord (a x : Nat) : Nat :=
  if tight a x then a else max a (maxWord x)

def includeRow (a : Nat) (xs : List Nat) := xs.foldl includeWord a
def runningMaximum (xs : List (List Nat)) := xs.foldl includeRow 0

private theorem singleBound (x m : Nat) :
    maxWord x ≤ m ↔ ∀ n < 110, (decode x n).natAbs ≤ m := by
  simpa [maximum, peak] using maximumSlots [[x]] m

private theorem step (a x : Nat) : includeWord a x = max a (maxWord x) := by
  unfold includeWord
  split
  · next h => exact (Nat.max_eq_left ((singleBound x a).mpr (tight_ok h).2)).symm
  · rfl

private theorem row (a m : Nat) (xs : List Nat) :
    includeRow a xs ≤ m ↔ a ≤ m ∧ ∀ x ∈ xs, ∀ n < 110, (decode x n).natAbs ≤ m := by
  unfold includeRow
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, step, Nat.max_le, singleBound, List.forall_mem_cons, and_assoc]

private theorem rows (a m : Nat) (xs : List (List Nat)) :
    xs.foldl includeRow a ≤ m ↔ a ≤ m ∧
      ∀ v ∈ xs, ∀ x ∈ v, ∀ n < 110, (decode x n).natAbs ≤ m := by
  induction xs generalizing a with
  | nil => simp
  | cons v xs ih =>
    simp only [List.foldl_cons, ih, row, List.forall_mem_cons, and_assoc]

theorem runMaximum (xs : List (List Nat)) : maximum xs = runningMaximum xs := by
  have h (m : Nat) : maximum xs ≤ m ↔ runningMaximum xs ≤ m := by
    simp only [maximumSlots,runningMaximum,rows,Nat.zero_le,true_and]
  exact Nat.le_antisymm ((h _).mpr (Nat.le_refl _)) ((h _).mp (Nat.le_refl _))

theorem runPeak (xs : List Nat) : peak xs = includeRow 0 xs := by
  simpa [maximum, runningMaximum] using runMaximum [xs]

def runningField (d : Control.Data) (raw : List (List Nat)) (basis : List Nat)
    (e : Int) (c : Nat) :=
  let mixed := subtract (localSite d c) raw (fresh d basis)
  charge 17 ⟨e,includeRow 0 mixed⟩ (measure (d.maps[c]?.getD []))

def runningCharge (d : Control.Data) (raw : List (List Nat)) (basis : List Nat)
    (whole : Control.Size) (count m : Nat) :=
  let cs := List.range count
  let t := charge 247 ⟨0, m⟩ (rowMeasure d.weights)
  let r := charge 20 ⟨t, runningMaximum (cs.map (projected d raw))⟩ (measure d.h)
  let e := charge 20 whole (measure d.p) + r
  let size : Control.Size := ⟨(cs.map (runningField d raw basis e)).foldl max 0,
    runningMaximum (cs.map (siteWords d raw basis))⟩
  charge count ⟨d.param.e, d.param.ma.toNat⟩ size

theorem runCharge (d raw basis whole count m) :
    parameterChargeAt d raw basis whole count m = runningCharge d raw basis whole count m := by
  have h (e) : fieldCharge d raw basis e = runningField d raw basis e := by
    funext c
    simp only [fieldCharge,runningField,runPeak]
  simp only [reduceRows,rowChargeAt,runningCharge,fieldSize,h,runMaximum]

#print axioms runMaximum
#print axioms runCharge
end Joint104.Literal.ControlPack
