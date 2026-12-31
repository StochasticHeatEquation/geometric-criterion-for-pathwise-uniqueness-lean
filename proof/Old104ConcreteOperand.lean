import Unified.Joint104.PositiveSource
import Old104OperandStages

noncomputable section
namespace Old104Adapter
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
open Old104Semantic
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512
abbrev OldI := Joint104.Literal.Fixed.I

def toI (a : OldI) : Interval := ⟨a.lo,a.hi⟩

theorem point_eq (a : ℤ) : toI (Joint104.Literal.Fixed.point a) = Fixed.point a := rfl
theorem add_eq (a b : OldI) : toI (Joint104.Literal.Fixed.add a b) =
    Fixed.add (toI a) (toI b) := rfl
theorem neg_eq (a : OldI) : toI (Joint104.Literal.Fixed.neg a) = Fixed.neg (toI a) := rfl
theorem mul_eq (a b : OldI) : toI (Joint104.Literal.Fixed.mul a b) =
    Fixed.mul (toI a) (toI b) := rfl
theorem divInt_eq (a : OldI) (k : ℤ) : toI (Joint104.Literal.Fixed.divInt a k) =
    Fixed.divInt (toI a) k := rfl
theorem inv_eq (a : OldI) : toI (Joint104.Literal.Fixed.inv a) = Fixed.inv (toI a) := rfl
theorem divide_eq (a b : OldI) : toI (Joint104.Literal.Fixed.divide a b) =
    Fixed.divide (toI a) (toI b) := rfl

theorem one_eq : toI Joint104.Literal.Fixed.one = Fixed.one := rfl

/-- New cross-representation equality only: the unchanged old scalar
    pi interval equals the ordinary literal cache endpoints. -/
theorem old_pi_eq : toI Joint104.Literal.Fixed.piGrid = Guard10.pi224 := by
  apply Guard10.extI
  decide +kernel

theorem old_series_eq (z : OldI) (k : ℕ) :
    toI (Joint104.Literal.Cardinal.series z k) = oldSeries (toI z) k := by
  induction k with
  | zero => exact one_eq
  | succ k ih =>
    simp only [Joint104.Literal.Cardinal.series, oldSeries,add_eq,divInt_eq,mul_eq,one_eq,ih]

theorem old_angle_eq (n i : ℕ) :
    toI (Joint104.Literal.Cardinal.angle n i) = oldAngle n i := by
  unfold Joint104.Literal.Cardinal.angle oldAngle
  rw [divInt_eq,mul_eq,old_pi_eq,point_eq]

theorem old_node_eq (n i : ℕ) :
    toI (Joint104.Literal.Cardinal.node n i) = oldNode n i := by
  unfold Joint104.Literal.Cardinal.node oldNode
  dsimp only
  rw [divInt_eq,add_eq,one_eq,neg_eq,add_eq,old_series_eq,neg_eq,mul_eq,old_angle_eq]
  rfl

theorem old_node_mem {n : ℕ} (i : Fin n) :
    inside (toI (Joint104.Literal.Cardinal.node n i))
      ((1-Real.cos (Unified.Local19.angle n i))/2) := by
  rw [old_node_eq]
  exact node_inside i

theorem old_recip_eq (a : OldI) :
    toI (Joint104.Literal.Cardinal.reciprocal a) = legacyReciprocal (toI a) := by
  unfold Joint104.Literal.Cardinal.reciprocal legacyReciprocal
  have e : (toI a).hi = a.hi := rfl
  rw [e]
  split
  · rw [neg_eq,inv_eq,neg_eq]
  · rw [inv_eq]

theorem old_recip_mem {a : OldI} {x : ℝ} (h : inside (toI a) x)
    (safe : a.hi < 0 ∨ 0 < a.lo) :
    inside (toI (Joint104.Literal.Cardinal.reciprocal a)) x⁻¹ := by
  rw [old_recip_eq]
  exact legacyReciprocal_mem h safe

theorem old_width_eq (xs : List (List OldI)) :
    Joint104.Literal.Cardinal.width xs = legacyWidth (xs.map fun r => r.map toI) := by
  unfold Joint104.Literal.Cardinal.width legacyWidth
  simp only [List.flatMap_map,List.map_map,Function.comp_def,toI]

theorem old_magnitude_eq (xs : List (List OldI)) :
    Joint104.Literal.Cardinal.magnitude xs = legacyMagnitude (xs.map fun r => r.map toI) := by
  unfold Joint104.Literal.Cardinal.magnitude legacyMagnitude
  simp only [List.flatMap_map,List.map_map,Function.comp_def,toI]

theorem old_cell {xs : List (List OldI)} {row : List OldI} {a : OldI}
    {x : ℝ} (hr : row ∈ xs) (ha : a ∈ row) (hx : inside (toI a) x) :
    CertDot.Holds (CertDot.start (toI a) (Joint104.Literal.Cardinal.width xs)) x ∧
    a.lo.natAbs ≤ Joint104.Literal.Cardinal.magnitude xs := by
  rw [old_width_eq,old_magnitude_eq]
  exact legacyCell (List.mem_map.mpr ⟨row,hr,rfl⟩) (List.mem_map.mpr ⟨a,ha,rfl⟩) hx

#print axioms old_pi_eq
#print axioms old_series_eq
#print axioms old_node_mem
#print axioms old_recip_mem
#print axioms old_width_eq
#print axioms old_magnitude_eq
#print axioms old_cell
open Joint104.Literal.Cardinal

theorem old_linear_len (x y : OldI) (row : List OldI) :
    (linear x y row).length = row.length+1 := by
  simp [linear]

/-- Exact actual old list/zipIndex coefficient, retaining original
    multiplication order and both padding zeros. -/
theorem old_linear_cell (x y : OldI) (row : List OldI) (i : ℕ)
    (hi : i ≤ row.length) :
    toI (atI (linear x y row) i) =
      legacyLinearPoint row.length i
        (toI (Joint104.Literal.Fixed.mul (Joint104.Literal.Fixed.neg y)
          (reciprocal (Joint104.Literal.Fixed.add x (Joint104.Literal.Fixed.neg y)))))
        (toI (Joint104.Literal.Fixed.mul (Joint104.Literal.Fixed.add Joint104.Literal.Fixed.one
          (Joint104.Literal.Fixed.neg y))
          (reciprocal (Joint104.Literal.Fixed.add x (Joint104.Literal.Fixed.neg y)))))
        (toI (atI (row++[Joint104.Literal.Fixed.point 0]) i))
        (toI (atI (Joint104.Literal.Fixed.point 0::row) i)) := by
  have h0 : i < (linear x y row).length := by rw [old_linear_len]; omega
  have h1 : i < (row++[Joint104.Literal.Fixed.point 0]).length := by simp; omega
  have h2 : i < (Joint104.Literal.Fixed.point 0::row).length := by simp; omega
  unfold linear at h0 ⊢
  simp only [atI,List.getElem?_eq_getElem h0,List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2,Option.getD_some]
  simp only [List.getElem_map,List.getElem_zipIdx,List.getElem_zip,Nat.zero_add]
  unfold legacyLinearPoint
  simp only [divInt_eq,add_eq,mul_eq,point_eq]

/-- Actual historic coefficient row update: its normalized old inverse is
    sound for the exact repeated Bernstein step with true source row. -/
theorem old_linear_mem {x y : OldI} {X Y : ℝ} {row : List OldI}
    {n : ℕ} {a : ℕ → ℝ}
    (hx : inside (toI x) X) (hy : inside (toI y) Y)
    (safe : (Joint104.Literal.Fixed.add x (Joint104.Literal.Fixed.neg y)).hi < 0 ∨
      0 < (Joint104.Literal.Fixed.add x (Joint104.Literal.Fixed.neg y)).lo)
    (hm : row.length=n+1)
    (ha : ∀ i, i ≤ n → inside (toI (atI row i)) (a i))
    (i : ℕ) (hi : i ≤ n+1) :
    inside (toI (atI (linear x y row) i))
      (CertConversion.step n (-Y/(X-Y)) ((1-Y)/(X-Y)) a i) := by
  rw [old_linear_cell x y row i (by omega)]
  have hd : inside (toI (Joint104.Literal.Fixed.add x (Joint104.Literal.Fixed.neg y))) (X-Y) := by
    rw [add_eq,neg_eq]
    exact sub_mem hx hy
  have hr := old_recip_mem hd safe
  have hl : inside (toI (Joint104.Literal.Fixed.mul (Joint104.Literal.Fixed.neg y)
    (reciprocal (Joint104.Literal.Fixed.add x (Joint104.Literal.Fixed.neg y))))) (-Y/(X-Y)) := by
    rw [mul_eq,neg_eq,div_eq_mul_inv]
    exact mul_mem (neg_mem hy) hr
  have hh : inside (toI (Joint104.Literal.Fixed.mul
    (Joint104.Literal.Fixed.add Joint104.Literal.Fixed.one (Joint104.Literal.Fixed.neg y))
    (reciprocal (Joint104.Literal.Fixed.add x (Joint104.Literal.Fixed.neg y))))) ((1-Y)/(X-Y)) := by
    rw [mul_eq,add_eq,one_eq,neg_eq,div_eq_mul_inv]
    exact mul_mem (sub_mem one_mem hy) hr
  have hA : inside (toI (atI (row++[Joint104.Literal.Fixed.point 0]) i))
      (if i≤n then a i else 0) := by
    split
    next h =>
      have h' : i < row.length := by omega
      unfold atI
      rw [List.getElem?_append_left h']
      exact ha i h
    next h =>
      have e : i = row.length := by omega
      subst i
      unfold atI
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      simp only [List.getElem?_cons_zero,Option.getD_some,point_eq]
      exact Fixed.point_mem 0
  have hB : inside (toI (atI (Joint104.Literal.Fixed.point 0::row) i))
      (if i=0 then 0 else a (i-1)) := by
    cases i with
    | zero => simpa only [ite_true,atI,List.getElem?_cons_zero,Option.getD_some,point_eq,Int.cast_zero] using Fixed.point_mem 0
    | succ i =>
      simp only [Nat.succ_ne_zero,ite_false,atI,List.getElem?_cons_succ,Nat.add_sub_cancel]
      exact ha i (by omega)
  have h := legacyLinearPoint_mem (m:=row.length) (i:=i) (by omega) hl hh hA hB
  have he : ((((row.length:ℤ)-i:ℤ):ℝ)*(if i≤n then a i else 0)*(-Y/(X-Y)) +
      (i:ℝ)*(if i=0 then 0 else a (i-1))*((1-Y)/(X-Y)))/(row.length:ℝ) =
      CertConversion.step n (-Y/(X-Y)) ((1-Y)/(X-Y)) a i := by
    rw [hm]
    unfold CertConversion.step
    push_cast
    by_cases e : i=0
    · subst i
      simp only [Nat.zero_le,ite_true,Nat.cast_zero,sub_zero,zero_mul,add_zero]
      ring
    · by_cases e' : i≤n
      · simp only [e,e',ite_false,ite_true]
        ring
      · have ei : i=n+1 := by omega
        subst i
        simp only [show ¬n+1≤n by omega,show n+1≠0 by omega,ite_false,Nat.cast_add,Nat.cast_one,
          sub_self,zero_mul,zero_add,Nat.add_sub_cancel]
        ring
  rw [←he]
  exact h
#print axioms old_linear_len
#print axioms old_linear_cell
#print axioms old_linear_mem
theorem old_fold_mem {ι : Type} (js : List ι) {f : ι → OldI}
    {g : ι → ℝ} {x : OldI} {X : ℝ} (hx : inside (toI x) X)
    (hs : ∀ j, inside (toI (f j)) (g j))
    (safe : ∀ j ∈ js, (Joint104.Literal.Fixed.add x (Joint104.Literal.Fixed.neg (f j))).hi < 0 ∨
      0 < (Joint104.Literal.Fixed.add x (Joint104.Literal.Fixed.neg (f j))).lo)
    {row : List OldI} {n : ℕ} {a : ℕ → ℝ} (hm : row.length=n+1)
    (ha : ∀ i ≤ n, inside (toI (atI row i)) (a i)) :
    let result := js.foldl (fun row j => linear x (f j) row) row
    result.length = n+js.length+1 ∧
    ∀ i ≤ n+js.length, inside (toI (atI result i))
      (CertConversion.fold (fun j => (-g j/(X-g j),(1-g j)/(X-g j))) n a js i) := by
  induction js generalizing row n a with
  | nil =>
    dsimp only [List.foldl_nil,List.length_nil,Nat.add_zero,CertConversion.fold]
    exact ⟨hm,ha⟩
  | cons j js ih =>
    have hm' : (linear x (f j) row).length = n+1+1 := by rw [old_linear_len,hm]
    have ha' : ∀ i ≤ n+1, inside (toI (atI (linear x (f j) row) i))
      (CertConversion.step n (-g j/(X-g j)) ((1-g j)/(X-g j)) a i) :=
      fun i hi => old_linear_mem hx (hs j) (safe j (by simp)) hm ha i hi
    have h := ih (fun k hk => safe k (by simp [hk])) hm' ha'
    dsimp only [List.foldl_cons,List.length_cons,CertConversion.fold]
    rw [show n+(js.length+1)=n+1+js.length by omega]
    exact h

theorem old_nodes_eq (n : ℕ) :
    nodes n = (List.finRange n).map (fun j => node n j.val) := by
  apply List.ext_getElem
  · simp [nodes]
  intro i h₀ h₁
  simp [nodes,List.getElem_map]

theorem other_indices_eq {n : ℕ} (i : Fin n) :
    CertConversion.other i = (List.finRange n).eraseIdx i.val := by
  unfold CertConversion.other
  apply (Finset.sortedLT_sort _).eq_of_mem_iff
    (List.sortedLT_iff_pairwise.mpr (List.Pairwise.eraseIdx i.val (List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange n))))
  intro j
  simp only [Finset.mem_sort,Finset.mem_erase,Finset.mem_univ,and_true,List.mem_eraseIdx_iff_getElem?]
  constructor
  · intro hj
    have h' : j.val < (List.finRange n).length := by simp
    refine ⟨j.val,fun e => hj (Fin.ext e),?_⟩
    simp
  · rintro ⟨k,hk,he⟩
    obtain ⟨he',eq⟩ := List.getElem?_eq_some_iff.mp he
    have eq' : k = j.val := by
      have t := congrArg Fin.val eq
      simpa using t
    intro hj
    exact hk (eq'.trans (congrArg Fin.val hj))

theorem old_other_eq {n : ℕ} (i : Fin n) :
    other (nodes n) i.val = (CertConversion.other i).map (fun j => node n j.val) := by
  rw [old_nodes_eq,other_indices_eq,List.eraseIdx_eq_take_drop_succ]
  unfold other
  simp only [List.map_append,List.map_take,List.map_drop]

theorem old_at_node {n : ℕ} (i : Fin n) :
    atI (nodes n) i.val = node n i.val := by
  unfold atI nodes
  have h : i.val < (List.range n).length := by simp
  simp

/-- Every actual old cardinal column encloses the exact current normalized
    Bernstein cardinal column, same sorted finite node list, not a new
    interval approximation. Requires the actual old grid separation proof. -/
theorem old_column_mem {n : ℕ} (i : Fin n)
    (safe : ∀ y ∈ other (nodes n) i.val,
      (atI (nodes n) i.val).hi < y.lo ∨ y.hi < (atI (nodes n) i.val).lo)
    (k : ℕ) (hk : k < n) :
    inside (toI (atI (column (nodes n) i.val) k))
      (CertConversion.column (fun j : Fin n => (1-Real.cos (Unified.Local19.angle n j))/2) i k) := by
  let t : Fin n → ℝ := fun j => (1-Real.cos (Unified.Local19.angle n j))/2
  have hn := old_node_mem i
  have hsafe (j : Fin n) (hj : j ∈ CertConversion.other i) :
      (Joint104.Literal.Fixed.add (node n i.val) (Joint104.Literal.Fixed.neg (node n j.val))).hi < 0 ∨
      0 < (Joint104.Literal.Fixed.add (node n i.val) (Joint104.Literal.Fixed.neg (node n j.val))).lo := by
    have hh := safe (node n j.val) (by rw [old_other_eq]; exact List.mem_map.mpr ⟨j,hj,rfl⟩)
    rw [old_at_node] at hh
    unfold Joint104.Literal.Fixed.add Joint104.Literal.Fixed.neg
    dsimp
    rcases hh with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hstart : ∀ k ≤ 0, inside (toI (atI [Joint104.Literal.Fixed.one] k)) ((fun _ => (1:ℝ)) k) := by
    intro k hk
    obtain rfl : k=0 := by omega
    simp only [atI,List.getElem?_cons_zero,Option.getD_some,one_eq]
    exact one_mem
  have h := old_fold_mem (CertConversion.other i) (f:=fun j => node n j.val)
    (g:=t) hn (fun j => old_node_mem j) hsafe (n:=0)
    (row:=[Joint104.Literal.Fixed.one]) (a:=fun _=>1) (by decide) hstart
  have len : (CertConversion.other i).length = n-1 := by simp [CertConversion.other,Finset.card_erase_of_mem]
  unfold column
  rw [old_at_node,old_other_eq,List.foldl_map]
  unfold CertConversion.column
  exact h.2 k (by rw [len]; omega)

#print axioms old_fold_mem
#print axioms old_other_eq
#print axioms old_at_node
#print axioms old_column_mem
theorem old_grid_mem {n : ℕ} (h : Grid (nodes n) n)
    (i : Fin n) (k : ℕ) (hk : k < n) :
    inside (toI (atI (column (nodes n) i.val) k))
      (CertConversion.column (fun j : Fin n => (1-Real.cos (Unified.Local19.angle n j))/2) i k) := by
  apply old_column_mem i _ k hk
  exact (h.2.2 i (List.mem_range.mpr i.isLt)).2.2.2

theorem old_computed_mem {n : ℕ} (h : Grid (nodes n) n)
    (i k : Fin n) :
    inside (toI (atI ((computed (nodes n))[i.val]?.getD []) k.val))
      (CertConversion.column (fun j : Fin n => (1-Real.cos (Unified.Local19.angle n j))/2) i k.val) := by
  have hi : i.val < (List.range (nodes n).length).length := by simp [nodes]
  unfold computed
  rw [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,List.getElem_range]
  exact old_grid_mem h i k k.isLt

/-- Use existing old certified grid witnesses, without rerunning old tests. -/
theorem old_allowed_grid {n : ℕ} (h : n ∈ Joint104.Literal.Cardinal.orders) :
    Grid (nodes n) n := (matrix h).1

theorem old_grid13 : Grid (nodes 13) 13 := by
  have h := valid13
  rw [h.1] at h
  exact h

theorem old_grid19 : Grid (nodes 19) 19 := by
  have h := valid19
  rw [h.1] at h
  exact h

theorem old_grid22 : Grid (nodes 22) 22 := old_allowed_grid (by decide)

#print axioms old_computed_mem
#print axioms old_allowed_grid
#print axioms old_grid13
#print axioms old_grid19
#print axioms old_grid22
theorem old_fold_len (x : OldI) (ys row : List OldI) :
    (ys.foldl (fun row y => linear x y row) row).length = row.length+ys.length := by
  induction ys generalizing row with
  | nil => simp
  | cons y ys ih => rw [List.foldl_cons,ih,old_linear_len,List.length_cons]; omega

theorem old_column_len {n : ℕ} (i : Fin n) :
    (column (nodes n) i.val).length = n := by
  unfold column
  rw [old_fold_len,old_other_eq,List.length_map]
  have h : (CertConversion.other i).length = n-1 := by simp [CertConversion.other,Finset.card_erase_of_mem]
  rw [h]
  simp only [List.length_cons,List.length_nil,zero_add]
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  omega

theorem computed_len (n : ℕ) : (computed (nodes n)).length=n := by simp [computed,nodes]

theorem computed_at {n : ℕ} (i : Fin n) :
    ((computed (nodes n))[i.val]?.getD []) = column (nodes n) i.val := by
  have hi : i.val < (List.range (nodes n).length).length := by simp [nodes]
  unfold computed
  rw [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,List.getElem_range]

theorem computed_row_mem {n : ℕ} (i : Fin n) :
    column (nodes n) i.val ∈ computed (nodes n) := by
  unfold computed
  exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr (by simp [nodes]),rfl⟩

theorem computed_cell_mem {n : ℕ} (i k : Fin n) :
    atI (column (nodes n) i.val) k.val ∈ column (nodes n) i.val := by
  have h : k.val < (column (nodes n) i.val).length := by rw [old_column_len]; exact k.isLt
  unfold atI
  rw [List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h

/-- New integer decoding condition for the unchanged historical literal
    cache, not a repeat of the original matrix or quadrature checks. -/
theorem amp_mag : magnitude (computed (nodes 22)) < 2^244 := by
  rw [exact22]
  decide +kernel

/-- Actual old amplitude-weight packed words, radius and magnitude are
    the true current real normalized cardinal conversion operand. -/
theorem old_amp_weight (cfg : Joint104.Literal.Nonzero.Config)
    (conv : Joint104.Literal.Nonzero.Converts cfg) (a i : Fin 22) :
    let word := ((cfg.weights[a.val]?.getD [])[i.val]?).getD 0
    CertDot.Holds ⟨(word:ℤ)-2^244,cfg.e⟩
      (CertConversion.column (fun j : Fin 22 => (1-Real.cos (Unified.Local19.angle 22 j))/2) i a.val) ∧
      |(word:ℤ)-2^244| ≤ cfg.ma := by
  let v := atI (column (nodes 22) i.val) a.val
  have hc := old_cell (computed_row_mem i) (computed_cell_mem i a) (old_grid_mem old_grid22 i a a.isLt)
  have hm : v.lo.natAbs < 2^244 := hc.2.trans_lt amp_mag
  have hp : 0 ≤ v.lo + (2:ℤ)^244 := by
    have hb : (v.lo.natAbs:ℤ) < (2:ℤ)^244 := by exact_mod_cast hm
    have hg : -v.lo ≤ (v.lo.natAbs:ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs _
    linarith only [hb,hg]
  unfold Joint104.Literal.Nonzero.Converts at conv
  dsimp only at conv
  have hword : ((cfg.weights[a.val]?.getD [])[i.val]?).getD 0 = (v.lo+2^244).toNat := by
    rw [conv.1]
    unfold encoded
    have h₀ : a.val < (List.range (computed (nodes 22)).length).length := by simp [computed_len]
    rw [List.getElem?_map,List.getElem?_eq_getElem h₀,Option.map_some,Option.getD_some,List.getElem_range,
      List.getElem?_map]
    have h₁ : i.val < (computed (nodes 22)).length := by rw [computed_len]; exact i.isLt
    rw [List.getElem?_eq_getElem h₁,Option.map_some,Option.getD_some]
    have he := computed_at i
    rw [List.getElem?_eq_getElem h₁,Option.getD_some] at he
    rw [he]
  dsimp only
  rw [hword,Int.toNat_of_nonneg hp,add_sub_cancel_right,conv.2.1,conv.2.2]
  refine ⟨hc.1,?_⟩
  rw [←Int.natCast_natAbs]
  exact Int.ofNat_le.mpr hc.2

#print axioms amp_mag
#print axioms old_amp_weight
end Old104Adapter