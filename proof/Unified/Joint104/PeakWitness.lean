import Unified.Joint104.ControlCircuit

namespace Joint104.Literal.ControlPack
open Control

private theorem boundedFold (xs : List α) (f : α → Nat) (a m : Nat) :
    xs.foldl (fun z x => max z (f x)) a ≤ m ↔ a ≤ m ∧ ∀ x ∈ xs, f x ≤ m := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.max_le, List.forall_mem_cons, and_assoc]

private theorem boundedMap (xs : List α) (f : α → Nat) (m : Nat) :
    (xs.map f).foldl max 0 ≤ m ↔ ∀ x ∈ xs, f x ≤ m := by
  have e := boundedFold (xs.map f) id 0 m
  constructor
  · intro h x hx
    exact (e.mp h).2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro h
    apply e.mpr
    refine ⟨Nat.zero_le _, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact h x hx

theorem maximumSlots (raw : List (List Nat)) (m : Nat) :
    maximum raw ≤ m ↔ ∀ v ∈ raw, ∀ x ∈ v, ∀ n < 110, (decode x n).natAbs ≤ m := by
  have word (x : Nat) : maxWord x ≤ m ↔ ∀ n < 110, (decode x n).natAbs ≤ m := by
    simpa only [maxWord, Nat.zero_le, true_and, List.mem_range, wordAbs_eq] using
      boundedFold (List.range 110) (wordAbs x) 0 m
  simp only [maximum, peak, boundedMap, word]

/-- Both list lookups must succeed. The slot is checked separately against
the 110 amplitudes represented in a word. -/
def slotAbs (raw : List (List Nat)) (j k n : Nat) : Option Nat :=
  raw[j]?.bind fun v => v[k]?.map fun x => wordAbs x n

/-- Each tight check bounds all 110 slots simultaneously. Only the slot
attaining the claimed maximum is read individually. -/
theorem maximumOfTight {raw : List (List Nat)} {m : Nat} (j k n : Nat)
    (hn : n < 110) (hit : slotAbs raw j k n = some m)
    (upper : raw.all (fun v => v.all (tight m)) = true) : maximum raw = m := by
  apply Nat.le_antisymm
  · apply (maximumSlots raw m).mpr
    intro v hv x hx i hi
    have row := List.all_eq_true.mp upper v hv
    exact (tight_ok (List.all_eq_true.mp row x hx)).2 i hi
  · have bound := (maximumSlots raw (maximum raw)).mp (Nat.le_refl _)
    cases hv : raw[j]? with
    | none => simp [slotAbs, hv] at hit
    | some v =>
      cases hx : v[k]? with
      | none => simp [slotAbs, hv, hx] at hit
      | some x =>
        have eq : (decode x n).natAbs = m := by
          simpa [slotAbs, hv, hx, wordAbs_eq] using hit
        rw [← eq]
        exact bound v (List.mem_of_getElem? hv) x (List.mem_of_getElem? hx) n hn

/-- The table peak may be reused for all boxes with the same five panels. -/
def parameterChargeAt (d : Control.Data) (raw : List (List Nat)) (basis : List Nat)
    (whole : Control.Size) (count m : Nat) :=
  let cs := List.range count
  let t := charge 247 ⟨0, m⟩ (measure d.weights)
  let r := charge 20 ⟨t, maximum (cs.map (projected d raw))⟩ (measure d.h)
  let e := charge 20 whole (measure d.p) + r
  charge count ⟨d.param.e, d.param.ma.toNat⟩ (fieldSize d raw basis e cs)

theorem parameterCharge_eq {raw m} (h : maximum raw = m) (d basis whole count) :
    parameterCharge d raw basis whole count = parameterChargeAt d raw basis whole count m := by
  subst m
  rfl

#print axioms maximumOfTight
#print axioms parameterCharge_eq
end Joint104.Literal.ControlPack
