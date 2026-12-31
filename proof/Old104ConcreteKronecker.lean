import Old104ConcreteOperand

noncomputable section
namespace Old104Adapter
open Joint104.Literal.Cardinal
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
set_option maxRecDepth 2048
set_option maxHeartbeats 180000

theorem flat_get {α β : Type} (xs : List α) (f : α → List β) (m : ℕ)
    (hf : ∀ x ∈ xs, (f x).length=m)
    {i j : ℕ} (hi : i < xs.length) (hj : j < m) :
    (xs.flatMap f)[i*m+j]? = (f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hlen := hf x (by simp)
    cases i with
    | zero =>
      simp only [List.flatMap_cons,zero_mul,zero_add,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [hlen]; exact hj)]
    | succ i =>
      have hix : i < xs.length := by simpa using hi
      simp only [List.flatMap_cons,Nat.succ_mul,List.getElem_cons_succ]
      rw [List.getElem?_append_right (by rw [hlen]; omega),hlen,
        show i*m+m+j-m=i*m+j by omega]
      exact ih (fun y hy => hf y (by simp [hy])) hix

theorem rows_len (a : List (List OldI)) : (rows a).length=a.length := by simp [rows]

theorem rows_at (a : List (List OldI)) (i : ℕ) (hi : i<a.length) :
    ((rows a)[i]?.getD []) = a.map (fun col => atI col i) := by
  unfold rows
  have h : i < (List.range a.length).length := by simpa
  rw [List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some,List.getElem_range]

theorem rows_at_len (a : List (List OldI)) (i : ℕ) (hi : i<a.length) :
    ((rows a)[i]?.getD []).length = a.length := by rw [rows_at a i hi,List.length_map]

/-- Original exact old Cardinal.product row-major coordinate:
    coefficient row i,j and sample column k,l. -/
theorem product_at (a b : List (List OldI)) {i j k l : ℕ}
    (hi : i<a.length) (hj : j<b.length) (hk : k<a.length) (hl : l<b.length) :
    atI ((product a b)[i*b.length+j]?.getD []) (k*b.length+l) =
      Joint104.Literal.Fixed.mul (atI (a[k]?.getD []) i) (atI (b[l]?.getD []) j) := by
  have hri : i < (rows a).length := by rw [rows_len]; exact hi
  have hrj : j < (rows b).length := by rw [rows_len]; exact hj
  have eA : (rows a)[i] = a.map (fun col => atI col i) := by
    have h := rows_at a i hi
    rw [List.getElem?_eq_getElem hri,Option.getD_some] at h
    exact h
  have eB : (rows b)[j] = b.map (fun col => atI col j) := by
    have h := rows_at b j hj
    rw [List.getElem?_eq_getElem hrj,Option.getD_some] at h
    exact h
  unfold product
  rw [flat_get (rows a) (fun s => (rows b).map fun t => s.flatMap fun x => t.map fun y => Joint104.Literal.Fixed.mul x y)
    b.length (by intro s hs; simp [rows_len]) hri hj]
  rw [List.getElem?_map,List.getElem?_eq_getElem hrj,Option.map_some,Option.getD_some,eA,eB]
  have hk' : k < (a.map (fun col => atI col i)).length := by simpa
  have hl' : l < (b.map (fun col => atI col j)).length := by simpa
  unfold atI at hk' hl' ⊢
  rw [flat_get (a.map (fun col => col[i]?.getD (Joint104.Literal.Fixed.point 0))) (fun x => (b.map (fun col => col[j]?.getD (Joint104.Literal.Fixed.point 0))).map fun y => Joint104.Literal.Fixed.mul x y)
    b.length (by intro x hx; simp) hk' hl]
  rw [List.getElem?_map,List.getElem?_eq_getElem hl',Option.map_some,Option.getD_some,List.getElem_map,List.getElem_map]
  simp only [List.getElem?_eq_getElem hk,List.getElem?_eq_getElem hl,Option.getD_some]

theorem product_row_mem (a b : List (List OldI)) {i j : ℕ}
    (hi : i<a.length) (hj : j<b.length) :
    ((product a b)[i*b.length+j]?.getD []) ∈ product a b := by
  have hri : i < (rows a).length := by rw [rows_len]; exact hi
  have hrj : j < (rows b).length := by rw [rows_len]; exact hj
  unfold product
  rw [flat_get (rows a) (fun s => (rows b).map fun t => s.flatMap fun x => t.map fun y => Joint104.Literal.Fixed.mul x y)
    b.length (by intro s hs; simp [rows_len]) hri hj]
  rw [List.getElem?_eq_getElem (by simp [rows_len,hj]),Option.getD_some]
  exact List.mem_flatMap.mpr ⟨_,List.getElem_mem hri,List.getElem_mem _⟩

theorem product_cell_mem (a b : List (List OldI)) {i j k l : ℕ}
    (hi : i<a.length) (hj : j<b.length) (hk : k<a.length) (hl : l<b.length) :
    atI ((product a b)[i*b.length+j]?.getD []) (k*b.length+l) ∈
      ((product a b)[i*b.length+j]?.getD []) := by
  have hri : i < (rows a).length := by rw [rows_len]; exact hi
  have hrj : j < (rows b).length := by rw [rows_len]; exact hj
  have eA : (rows a)[i] = a.map (fun col => atI col i) := by
    have h := rows_at a i hi
    rw [List.getElem?_eq_getElem hri,Option.getD_some] at h
    exact h
  have eB : (rows b)[j] = b.map (fun col => atI col j) := by
    have h := rows_at b j hj
    rw [List.getElem?_eq_getElem hrj,Option.getD_some] at h
    exact h
  have e := product_at a b hi hj hk hl
  rw [e]
  unfold product
  rw [flat_get (rows a) (fun s => (rows b).map fun t => s.flatMap fun x => t.map fun y => Joint104.Literal.Fixed.mul x y)
    b.length (by intro s hs; simp [rows_len]) hri hj]
  rw [List.getElem?_map,List.getElem?_eq_getElem hrj,Option.map_some,Option.getD_some,eA,eB]
  exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨a[k],List.getElem_mem hk,by simp [List.getElem?_eq_getElem hk]⟩,
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨b[l],List.getElem_mem hl,by simp [List.getElem?_eq_getElem hl]⟩,rfl⟩⟩

#print axioms flat_get
#print axioms product_at
#print axioms product_row_mem
#print axioms product_cell_mem
theorem flat_len {α β : Type} (xs : List α) (f : α → List β) (m : ℕ)
    (hf : ∀ x ∈ xs, (f x).length=m) :
    (xs.flatMap f).length = xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,hf x (by simp),ih (fun y hy => hf y (by simp [hy])),List.length_cons,Nat.succ_mul]
    omega

theorem product_len (a b : List (List OldI)) :
    (product a b).length = a.length*b.length := by
  unfold product
  rw [flat_len _ _ b.length (by intro s hs; simp [rows_len]),rows_len]

theorem product_row_len (a b : List (List OldI)) {i j : ℕ}
    (hi : i<a.length) (hj : j<b.length) :
    ((product a b)[i*b.length+j]?.getD []).length = a.length*b.length := by
  have hri : i < (rows a).length := by rw [rows_len]; exact hi
  have hrj : j < (rows b).length := by rw [rows_len]; exact hj
  have eA : ((rows a)[i]).length = a.length := by
    have h := rows_at_len a i hi
    rw [List.getElem?_eq_getElem hri,Option.getD_some] at h
    exact h
  have eB : ((rows b)[j]).length = b.length := by
    have h := rows_at_len b j hj
    rw [List.getElem?_eq_getElem hrj,Option.getD_some] at h
    exact h
  unfold product
  rw [flat_get (rows a) (fun s => (rows b).map fun t => s.flatMap fun x => t.map fun y => Joint104.Literal.Fixed.mul x y)
    b.length (by intro s hs; simp [rows_len]) hri hj]
  rw [List.getElem?_map,List.getElem?_eq_getElem hrj,Option.map_some,Option.getD_some]
  rw [flat_len _ _ b.length (by intro x hx; simp [eB]),eA]

theorem flat_bound {n m i j : ℕ} (hi : i < n) (hj : j < m) :
    i*m+j < n*m := by
  have h₀ : i*m+j < (i+1)*m := by rw [Nat.add_mul,one_mul]; omega
  exact h₀.trans_le (Nat.mul_le_mul_right _ (by omega))

theorem ref_low (a b : List (List OldI)) {i j k l : ℕ}
    (hi : i<a.length) (hj : j<b.length) (hk : k<a.length) (hl : l<b.length) :
    (((reference a b).low[i*b.length+j]?.getD [])[k*b.length+l]?).getD 0 =
      (atI ((product a b)[i*b.length+j]?.getD []) (k*b.length+l)).lo := by
  have hu : i*b.length+j < (product a b).length := by rw [product_len]; exact flat_bound hi hj
  have hv : k*b.length+l < ((product a b)[i*b.length+j]?.getD []).length := by
    rw [product_row_len a b hi hj]; exact flat_bound hk hl
  unfold reference
  dsimp only
  rw [List.getElem?_map,List.getElem?_eq_getElem hu,Option.map_some,Option.getD_some,List.getElem?_map]
  have hv' : k*b.length+l < ((product a b)[i*b.length+j]).length := by
    rw [List.getElem?_eq_getElem hu,Option.getD_some] at hv
    exact hv
  unfold atI
  rw [List.getElem?_eq_getElem hv',Option.map_some]
  simp only [Option.getD_some,List.getElem?_eq_getElem hv']

#print axioms product_len
#print axioms ref_low
end Old104Adapter
