import L18A25ZeroCut
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Literal.Cardinal Joint104.Control Joint104.Literal.Upstream
open Unified.Theory07.Grid CertDot CertBatch Unified.Theory06 Unified.Local19 SHEUnified.R1
open CertZero Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option profiler true
set_option exponentiation.threshold 512

theorem zero_curve (n : ℕ) (a : ℕ → ℝ) : curve n 0 a = a 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [curve,mix,ih]

theorem zero_field (b : CertBoxes.Box) (x y : ℝ) (k : ℕ) :
    CertZero.fields (CertStream.B b) (CertStream.d b) 0 x y k = CertStream.B b k 0 := by
  unfold CertZero.fields
  split
  next hk =>
    have hshift (s : ℝ) : paperShift (N:=19) (at19 (CertStream.d b k)) 0 s = 0 := by
      unfold paperShift
      simp only [sub_zero,zero_mul,add_zero,inv_one,one_pow,zero_div,one_mul,value_curve,zero_curve,CertStream.dz b k hk]
    simp only [R,value_curve,zero_curve,paperTransform,hshift,mul_zero,MeasureTheory.integral_zero,sub_zero]
  next h => exact zero_curve _ _

theorem zero_weight_sum (b : CertBoxes.Box) (j : Fin 15) (x y : ℝ) :
    (∑ q : Fin 17, CertStream.B b q.val 0 * CertBatch.w j x y (fieldEquivZero25 q)) = CertStream.row b j 0 x y := by
  unfold CertStream.row
  rw [← CertBatch.rowDot (CertZero.fields (CertStream.B b) (CertStream.d b)) j 0 x y]
  apply Fintype.sum_equiv fieldEquivZero25
  intro q
  rw [zero_field,fieldEquiv_key]

theorem node_unit {n : ℕ} (i : Fin n) : normalized i ∈ Set.Icc (0:ℝ) 1 := by
  unfold normalized
  exact ⟨by linarith [Real.cos_le_one (angle n i)],by linarith [Real.neg_one_le_cos (angle n i)]⟩

theorem matrix_at_pair (r : Local.Input) {n m : ℕ} (i : Fin n) (k : Fin m) :
    (boxMatrices r (nodes n) (nodes m))[i.val*m+k.val]? = some (boxMatrix r (Cardinal.node n i.val) (Cardinal.node m k.val)) := by
  have hi : i.val < (nodes n).length := by simp [nodes]
  have hk : k.val < (nodes m).length := by simp [nodes]
  unfold boxMatrices
  rw [flat_get (nodes n) (fun x => (nodes m).map (fun y => boxMatrix r x y)) m (by intro x hx; simp [nodes]) hi k.isLt]
  rw [List.getElem?_map,List.getElem?_eq_getElem hk,Option.map_some]
  have a := old_at_node i
  have b := old_at_node k
  rw [atI,List.getElem?_eq_getElem hi,Option.getD_some] at a
  rw [atI,List.getElem?_eq_getElem hk,Option.getD_some] at b
  rw [a,b]

theorem matrix_at_len (r : Local.Input) (n m : ℕ) : (boxMatrices r (nodes n) (nodes m)).length = n*m := by
  unfold boxMatrices
  rw [flat_len _ _ m (by intro x hx; simp [nodes])]
  simp [nodes]

theorem initial_fields {r : Local.Input} {row : Joint104.Bernstein.Row} {b : Box} {op : Operand}
    (h : Joint104.Control.Origin row r b op) :
    ∃ ps, Joint104.Bernstein.polys row.weights = some ps ∧
      let p := coefficientGrid ps
      let c := p.map fun col => (atI col 0).lo
      let mats := boxMatrices r (nodes b.nx) (nodes b.nb)
      let es := mats.map fun m => cutRow c (width p) m.2
      boxDomain r ∧ mats.all Prod.fst = true ∧
      op.low = (List.range 15).map (fun j => es.map fun row => row.1[j]?.getD 0) ∧
      op.e = (es.map Prod.snd).foldl max 0 := by
  unfold Joint104.Control.Origin initial at h
  simp only [guard,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨_,hd,ps,hp,_,hl,_,hm,he⟩ := h
  refine ⟨ps,hp,guard_true hd,guard_true hm,?_,?_⟩
  · exact (congrArg Operand.low he).symm
  · exact (congrArg Operand.e he).symm

theorem initial_cell {r : Local.Input} {row : Joint104.Bernstein.Row} {b : Box} {d : Data} {op : Operand}
    (hs : Source r row b d) (h : Joint104.Control.Origin row r b op)
    (j : Fin 15) (u : Fin b.nx) (v : Fin b.nb) :
    Holds ⟨((op.low[j.val]?.getD [])[u.val*b.nb+v.val]?).getD 0,op.e⟩
      (CertStream.row (Old104Bernstein.toBox row) j 0 (localXReal r (normalized u)) (localYReal r (normalized v))) := by
  obtain ⟨ps,hp,hdom,hm,hlo,he⟩ := initial_fields h
  obtain ⟨ps',hp',hd,_,_,_,_,_⟩ := source_fields hs
  have eps : ps'=ps := Option.some.inj (hp'.symm.trans hp)
  subst ps'
  rw [←hd] at hlo he
  let i := u.val*b.nb+v.val
  let mat := boxMatrices r (nodes b.nx) (nodes b.nb)
  let M := boxMatrix r (Cardinal.node b.nx u.val) (Cardinal.node b.nb v.val)
  let a := d.p.map (fun col => (atI col 0).lo)
  let es := mat.map fun m => cutRow a (width d.p) m.2
  have hM : mat[i]? = some M := matrix_at_pair r u v
  obtain ⟨hi,hM'⟩ := List.getElem?_eq_some_iff.mp hM
  have hMem : M ∈ mat := List.mem_of_getElem? hM
  have hguard : M.1=true := List.all_eq_true.mp hm _ hMem
  have hdim : M.2.length=15 ∧ ∀ c ∈ M.2, c.length=17 := dimensions _
  have hw (q : CertBatch.Q) := old_boxMatrix_field_mem r hdom (old_node_mem u) (old_node_mem v) (node_unit u) hguard j q
  have hcell := cut_row_mem hs M.2 j hdim.1 hdim.2 (localXReal r (normalized u)) (localYReal r (normalized v)) hw
  change Holds ⟨(cutRow a (width d.p) M.2).1[j.val]?.getD 0,
     (cutRow a (width d.p) M.2).2⟩
       (∑ q : Fin 17, CertStream.B (Old104Bernstein.toBox row) q.val 0 *
         CertBatch.w j (localXReal r (normalized u)) (localYReal r (normalized v)) (fieldEquivZero25 q)) at hcell
  rw [zero_weight_sum] at hcell
  have hEs : es[i]? = some (cutRow a (width d.p) M.2) := by
    unfold es
    rw [List.getElem?_map,hM,Option.map_some]
  have hE : (cutRow a (width d.p) M.2).2 ≤ op.e := by
    rw [he]
    exact Old104Semantic.le_fold_max _ _ _ (List.mem_map.mpr ⟨_,List.mem_of_getElem? hEs,rfl⟩)
  have hc : ((op.low[j.val]?.getD [])[i]?).getD 0 = ((cutRow a (width d.p) M.2).1[j.val]?.getD 0) := by
    rw [hlo,List.getElem?_map,List.getElem?_eq_getElem (show j.val < (List.range 15).length by simpa using j.isLt),Option.map_some,Option.getD_some,List.getElem_range]
    change ((es.map fun row => row.1[j.val]?.getD 0)[i]?).getD 0 = _
    rw [List.getElem?_map,hEs,Option.map_some,Option.getD_some]
  rw [hc]
  exact CertDot.widen (a:=⟨(cutRow a (width d.p) M.2).1[j.val]?.getD 0,(cutRow a (width d.p) M.2).2⟩)
    (x:=CertStream.row (Old104Bernstein.toBox row) j 0 (localXReal r (normalized u)) (localYReal r (normalized v)))
    (r:=op.e) hcell hE

#print axioms zero_curve
#print axioms zero_field
#print axioms zero_weight_sum
#print axioms matrix_at_pair
#print axioms initial_fields
#print axioms initial_cell
end Old104Adapter
