import Unified.Joint104.ScanGrid

namespace Joint104.Literal.AngularCompletion
open Joint104.Literal.Angular

private theorem foldMaxBounds (xs : List Nat) (a : Nat) :
    a ≤ xs.foldl max a ∧ ∀ v ∈ xs, v ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    obtain ⟨base,rest⟩ := ih (max a x)
    refine ⟨Nat.le_trans (Nat.le_max_left a x) base,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact Nat.le_trans (Nat.le_max_right _ _) base
    · exact rest v h

private theorem ceilingBound {v q : Nat} (h : v < q) :
    (v*1073741824 + q - 1)/q ≤ 1073741824 := by
  have pos : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le v) h
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  change v*1073741824 + q - 1 < 1073741825*q
  omega

private theorem lastKnot {u i r : Nat} (hu : u ≤ 1073741824)
    (eq : 131072*i + r = u) : i ≤ 8192 ∧ (i = 8192 → r = 0) := by
  omega

/-- The two lookups made by weight, including the exact last knot. -/
def SafeIndex (b v : Nat) : Prop :=
  let u := (v*2^30 + 2^b - 1)/2^b
  let i := u/131072
  let r := u%131072
  i ≤ 8192 ∧ min (i+1) 8192 ≤ 8192 ∧ (i = 8192 → r = 0)

theorem indexBound (vs : List (List Nat)) :
    ∀ row ∈ vs, ∀ v ∈ row, SafeIndex (bits (greatest (vs.map greatest))) v := by
  intro row hr v hv
  have le : v ≤ greatest (vs.map greatest) :=
    Nat.le_trans ((foldMaxBounds row 0).2 v hv)
      ((foldMaxBounds (vs.map greatest) 0).2 (greatest row)
        (List.mem_map.mpr ⟨row,hr,rfl⟩))
  let peak := greatest (vs.map greatest)
  have lt : peak < 2^(bits peak) := by
    by_cases h : peak = 0
    · simp [h,bits]
    · rw [bits,ite_eq_right h]
      exact Nat.lt_log2_self
  have hu := ceilingBound (Nat.lt_of_le_of_lt le lt)
  let u := (v*2^30 + 2^(bits peak) - 1)/2^(bits peak)
  change u ≤ 1073741824 at hu
  have t := lastKnot hu (Nat.div_add_mod u 131072)
  exact ⟨t.1,Nat.min_le_right _ _,t.2⟩

/-- Every operand uses certified knots on the nonzero branch of result. -/
theorem operandIndexBound {x g e f} (h : Operand x g e f) :
    let ps := (List.range (e.count.toNat+1)).map (node g e)
    let m := radius g
    let d := degree m ps
    let vs := (List.range (2*m+1)).map fun (i : Nat) => values d ps ((i : Int)-m)
    let peak := greatest (vs.map greatest)
    ∀ row ∈ vs, ∀ v ∈ row,
      let u := (v*2^30 + 2^(bits peak) - 1)/2^(bits peak)
      let i := u/131072
      let j := min (i+1) 8192
      SafeIndex (bits peak) v ∧ (x.j*peak ≠ 0 →
        Least x.j i (f i) ∧ Least x.j j (f j)) := by
  intro ps m d vs peak row hr v hv u i j
  have safe := indexBound vs row hr v hv
  refine ⟨safe,?_⟩
  intro active
  have pos : 0 < x.j := Nat.pos_of_ne_zero (fun hz => active (by rw [hz,Nat.zero_mul]))
  have knots := h.2.2.2.1 pos
  exact ⟨knots i safe.1,knots j safe.2.1⟩

#print axioms indexBound
#print axioms operandIndexBound
end Joint104.Literal.AngularCompletion
