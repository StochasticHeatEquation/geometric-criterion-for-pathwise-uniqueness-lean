import Old104FieldWeightCore

noncomputable section
namespace Old104Adapter
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open Joint104.Literal.Width Joint104.Literal.Upstream Joint104.Literal.Cardinal
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 512

theorem weight_atI {xs : List OldI} {ys : List ℝ}
    (h : List.Forall₂ (fun i q => inside (toI i) q) xs ys) (i : ℕ) :
    inside (toI (atI xs i)) (ys[i]?.getD 0) := by
  induction h generalizing i with
  | nil => simpa [atI,point_eq] using (Fixed.point_mem 0)
  | cons h hs ih =>
    cases i with
    | zero => simpa [atI] using h
    | succ i => simpa [atI] using ih i

def placementCell (xs : List ℝ) (j : Fin 15) (i : ℕ) : ℝ :=
  match ((placement[j.val]?.getD (0,[])).2.lookup i) with
  | none => 0
  | some k => (xs[k]?).getD 0

theorem expand_cell (xs : List OldI) (j : Fin 15) (i : ℕ) (hi : i<17) :
    atI ((expandWeights xs)[j.val]?.getD []) i =
      match ((placement[j.val]?.getD (0,[])).2.lookup i) with
      | none => Joint104.Literal.Fixed.point 0
      | some k => atI xs k := by
  have hj : j.val < placement.length := by exact j.isLt
  have hj' : j.val < (expandWeights xs).length := by rw [(dimensions xs).1]; exact j.isLt
  unfold expandWeights at hj' ⊢
  simp only [List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hj,List.getElem_map,Option.getD_some]
  have h : i < ((List.range 17).map (fun q =>
    match (placement[j.val]).2.lookup q with
    | none => Joint104.Literal.Fixed.point 0
    | some k => atI xs k)).length := by simpa using hi
  change (((List.range 17).map (fun q =>
    match (placement[j.val]).2.lookup q with
    | none => Joint104.Literal.Fixed.point 0
    | some k => atI xs k))[i]?.getD (Joint104.Literal.Fixed.point 0)) = _
  rw [List.getElem?_eq_getElem h,Option.getD_some,List.getElem_map,List.getElem_range]
  rfl

/-- Exact layout for the literal 15-by-17 table. Zero slots really are
zero, not omitted assumptions. -/
theorem placement_weight_eq (x β : ℝ) (hx : x ≠ 0) (hd : (2-β)*x ≠ 0)
    (ht : 1-β ≠ 0) (j : Fin 15) (i : ℕ) :
    placementCell (oldRealWeights x β (CertRows.shape x)) j i = CertStream.weight j x β i := by
  fin_cases j
  · by_cases h0 : i = 0
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · by_cases h1 : i = 5
      · subst i
        norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
          try ring <;> field_simp [hx,hd,ht] <;> ring
      · by_cases h2 : i = 1
        · subst i
          norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
            try ring <;> field_simp [hx,hd,ht] <;> ring
        · by_cases h3 : i = 2
          · subst i
            norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
              try ring <;> field_simp [hx,hd,ht] <;> ring
          · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0,beq_false_of_ne h1,Ne.symm h1,beq_false_of_ne h2,Ne.symm h2,beq_false_of_ne h3,Ne.symm h3]
  · by_cases h0 : i = 9
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · by_cases h1 : i = 10
      · subst i
        norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
          try ring <;> field_simp [hx,hd,ht] <;> ring
      · by_cases h2 : i = 11
        · subst i
          norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
            try ring <;> field_simp [hx,hd,ht] <;> ring
        · by_cases h3 : i = 12
          · subst i
            norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
              try ring <;> field_simp [hx,hd,ht] <;> ring
          · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0,beq_false_of_ne h1,Ne.symm h1,beq_false_of_ne h2,Ne.symm h2,beq_false_of_ne h3,Ne.symm h3]
  · by_cases h0 : i = 1
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · by_cases h1 : i = 2
      · subst i
        norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
          try ring <;> field_simp [hx,hd,ht] <;> ring
      · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0,beq_false_of_ne h1,Ne.symm h1]
  · by_cases h0 : i = 1
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · by_cases h1 : i = 2
      · subst i
        norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
          try ring <;> field_simp [hx,hd,ht] <;> ring
      · by_cases h2 : i = 6
        · subst i
          norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
            try ring <;> field_simp [hx,hd,ht] <;> ring
        · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0,beq_false_of_ne h1,Ne.symm h1,beq_false_of_ne h2,Ne.symm h2]
  · by_cases h0 : i = 3
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0]
  · by_cases h0 : i = 3
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · by_cases h1 : i = 7
      · subst i
        norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
          try ring <;> field_simp [hx,hd,ht] <;> ring
      · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0,beq_false_of_ne h1,Ne.symm h1]
  · by_cases h0 : i = 12
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · by_cases h1 : i = 13
      · subst i
        norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
          try ring <;> field_simp [hx,hd,ht] <;> ring
      · by_cases h2 : i = 14
        · subst i
          norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
            try ring <;> field_simp [hx,hd,ht] <;> ring
        · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0,beq_false_of_ne h1,Ne.symm h1,beq_false_of_ne h2,Ne.symm h2]
  · by_cases h0 : i = 12
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · by_cases h1 : i = 13
      · subst i
        norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
          try ring <;> field_simp [hx,hd,ht] <;> ring
      · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0,beq_false_of_ne h1,Ne.symm h1]
  · by_cases h0 : i = 4
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · by_cases h1 : i = 8
      · subst i
        norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
          try ring <;> field_simp [hx,hd,ht] <;> ring
      · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0,beq_false_of_ne h1,Ne.symm h1]
  · by_cases h0 : i = 15
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · by_cases h1 : i = 16
      · subst i
        norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
          try ring <;> field_simp [hx,hd,ht] <;> ring
      · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0,beq_false_of_ne h1,Ne.symm h1]
  · by_cases h0 : i = 4
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0]
  · by_cases h0 : i = 15
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0]
  · by_cases h0 : i = 3
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0]
  · by_cases h0 : i = 0
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0]
  · by_cases h0 : i = 0
    · subst i
      norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
        try ring <;> field_simp [hx,hd,ht] <;> ring
    · by_cases h1 : i = 4
      · subst i
        norm_num [placementCell,placement,List.lookup,oldRealWeights,CertStream.weight,CertRows.coeff,CertRows.P] <;>
          try ring <;> field_simp [hx,hd,ht] <;> ring
      · simp [placementCell,placement,List.lookup,CertStream.weight,CertRows.coeff,CertRows.P,beq_false_of_ne h0,Ne.symm h0,beq_false_of_ne h1,Ne.symm h1]

theorem old_expand_weight_sound {xs : List OldI} {x β : ℝ}
    (h : List.Forall₂ (fun i q => inside (toI i) q) xs (oldRealWeights x β (CertRows.shape x)))
    (hx : x ≠ 0) (hd : (2-β)*x ≠ 0) (ht : 1-β ≠ 0)
    (j : Fin 15) (q : CertBatch.Q) :
    inside (toI (atI ((expandWeights xs)[j.val]?.getD []) (CertBatch.key q))) (CertBatch.w j x β q) := by
  have hi : CertBatch.key q < 17 := by
    cases q <;> simp [CertBatch.key] <;> omega
  have he := placement_weight_eq x β hx hd ht j (CertBatch.key q)
  change placementCell _ j (CertBatch.key q) = CertBatch.w j x β q at he
  rw [← he,expand_cell xs j _ hi]
  unfold placementCell
  split
  · rw [point_eq]; exact Fixed.point_mem 0
  · exact weight_atI h _

#print axioms weight_atI
#print axioms expand_cell
#print axioms placement_weight_eq
#print axioms old_expand_weight_sound
end Old104Adapter
