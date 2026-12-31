import L18A25ZeroInitial
import Old104ConcreteParameter
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Literal.Cardinal Joint104.Control
open Unified.Theory07.Grid CertDot CertConversion Unified.Local19 Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 250000
set_option profiler true
set_option exponentiation.threshold 512

def flatEquiv (n m : ℕ) : (Fin n × Fin m) ≃ Fin (n*m) := finProdFinEquiv

theorem expected_cell (b : Box) (hx : b.nx ∈ orders) (hy : b.nb ∈ orders)
    (a i : Fin b.nx × Fin b.nb) :
    Holds ⟨((((expected b).low[a.1.val*b.nb+a.2.val]?.getD [])[i.1.val*b.nb+i.2.val]?).getD 0),(expected b).e⟩
      (column Old104Adapter.normalized i.1 a.1.val * column Old104Adapter.normalized i.2 a.2.val) ∧
    |((((expected b).low[a.1.val*b.nb+a.2.val]?.getD [])[i.1.val*b.nb+i.2.val]?).getD 0)| ≤ (expected b).ma := by
  unfold expected
  have ha := old_computed_mem (old_allowed_grid hx) i.1 a.1
  have hb := old_computed_mem (old_allowed_grid hy) i.2 a.2
  have h := old_reference_cell (computed (nodes b.nx)) (computed (nodes b.nb))
    (i:=a.1.val) (j:=a.2.val) (k:=i.1.val) (l:=i.2.val)
    (by rw [computed_len]; exact a.1.isLt) (by rw [computed_len]; exact a.2.isLt)
    (by rw [computed_len]; exact i.1.isLt) (by rw [computed_len]; exact i.2.isLt) ha hb
  change _ ∧ _ at h
  have hX : (fun z : Fin b.nx => (1-Real.cos (Unified.Local19.angle b.nx z.val))/2) = @Old104Adapter.normalized b.nx := by
    funext z
    rfl
  have hY : (fun z : Fin b.nb => (1-Real.cos (Unified.Local19.angle b.nb z.val))/2) = @Old104Adapter.normalized b.nb := by
    funext z
    rfl
  rw [hX,hY] at h
  simpa only [computed_len] using h

theorem expected_len (b : Box) (u : Fin b.nx) (v : Fin b.nb) :
    ((expected b).low[u.val*b.nb+v.val]?.getD []).length=b.nx*b.nb := by
  unfold expected reference
  dsimp only
  let a := computed (nodes b.nx)
  let c := computed (nodes b.nb)
  have hu : u.val<a.length := by rw [computed_len]; exact u.isLt
  have hv : v.val<c.length := by rw [computed_len]; exact v.isLt
  have hi : u.val*b.nb+v.val < (product a c).length := by
    rw [product_len,computed_len,computed_len]
    exact flat_bound u.isLt v.isLt
  change ((((product a c).map (fun row=>row.map (·.lo)))[u.val*b.nb+v.val]?).getD []).length = _
  rw [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,List.length_map]
  have h := product_row_len a c hu hv
  rw [computed_len,computed_len,List.getElem?_eq_getElem hi,Option.getD_some] at h
  exact h

theorem initial_len {r : Local.Input} {row : Joint104.Bernstein.Row} {b : Box} {op : Operand}
    (h : Joint104.Control.Origin row r b op) (j : Fin 15) :
    (op.low[j.val]?.getD []).length=b.nx*b.nb := by
  obtain ⟨ps,hp,hdom,hm,hlo,he⟩ := initial_fields h
  rw [hlo,List.getElem?_map,List.getElem?_eq_getElem (show j.val < (List.range 15).length by simpa using j.isLt),Option.map_some,Option.getD_some]
  simp only [List.length_map,matrix_at_len]

/-- Both old zero variants use exactly these source and cardinal operands;
    retaining their supplied shared integer caps. -/
theorem zero_dot_of_operands {r : Local.Input} {row : Joint104.Bernstein.Row} {b : Box}
    {d : Data} {op : Operand} (hs : Source r row b d) (h : Joint104.Control.Origin row r b op)
    (hx : b.nx ∈ orders) (hy : b.nb ∈ orders)
    (j : Fin 15) (u : Fin b.nx) (v : Fin b.nb)
    (hcap : ∀ k : Fin (b.nx*b.nb), |((op.low[j.val]?.getD [])[k.val]?).getD 0| ≤ op.ma) :
    Holds ⟨Cut.dot ((expected b).low[u.val*b.nb+v.val]?.getD []) (op.low[j.val]?.getD []) / Joint104.Literal.Fixed.S,
       1+Joint104.Literal.Fixed.up ((b.nx*b.nb:ℕ)*( (expected b).e*op.ma+op.e*(expected b).ma+(expected b).e*op.e)) Joint104.Literal.Fixed.S⟩
      (∑ i : Fin b.nx × Fin b.nb,
        (column Old104Adapter.normalized i.1 u.val * column Old104Adapter.normalized i.2 v.val) *
        CertStream.row (Old104Bernstein.toBox row) j 0 (localXReal r (normalized i.1)) (localYReal r (normalized i.2))) := by
  let e := flatEquiv b.nx b.nb
  let a := (expected b).low[u.val*b.nb+v.val]?.getD []
  let bs := op.low[j.val]?.getD []
  let A : Fin (b.nx*b.nb) → Cell := fun k => ⟨a[k.val]?.getD 0,(expected b).e⟩
  let C : Fin (b.nx*b.nb) → Cell := fun k => ⟨bs[k.val]?.getD 0,op.e⟩
  let x := fun k : Fin (b.nx*b.nb) => column Old104Adapter.normalized (e.symm k).1 u.val * column Old104Adapter.normalized (e.symm k).2 v.val
  let y := fun k : Fin (b.nx*b.nb) => CertStream.row (Old104Bernstein.toBox row) j 0
    (localXReal r (normalized (e.symm k).1)) (localYReal r (normalized (e.symm k).2))
  have hidx (k : Fin (b.nx*b.nb)) : (e.symm k).1.val*b.nb+(e.symm k).2.val=k.val :=
    calc
      (e.symm k).1.val*b.nb+(e.symm k).2.val = (e (e.symm k)).val := by
        change _ = (e.symm k).2.val+b.nb*(e.symm k).1.val
        ac_rfl
      _ = k.val := congrArg Fin.val (e.apply_symm_apply k)
  have ha (k : Fin (b.nx*b.nb)) : Holds (A k) (x k) ∧ |(A k).center| ≤ (expected b).ma := by
    have he := expected_cell b hx hy (u,v) (e.symm k)
    rw [hidx k] at he
    exact he
  have hb (k : Fin (b.nx*b.nb)) : Holds (C k) (y k) := by
    have he := initial_cell hs h j (e.symm k).1 (e.symm k).2
    rw [hidx k] at he
    exact he
  have hd := Old104Semantic.old_dot_enclosed (a:=A) (b:=C) (fun k => (ha k).1) hb
    (fun k => (ha k).2) hcap (fun _ => le_rfl) (fun _ => le_rfl)
  have hc : center A C = Cut.dot a bs := by
    rw [cut_dot_sum,zip_sum_fin a bs (b.nx*b.nb) (expected_len b u v) (initial_len h j)]
    rfl
  rw [hc] at hd
  have he : (∑ k, x k*y k) = ∑ i : Fin b.nx × Fin b.nb,
        (column Old104Adapter.normalized i.1 u.val * column Old104Adapter.normalized i.2 v.val) *
        CertStream.row (Old104Bernstein.toBox row) j 0 (localXReal r (normalized i.1)) (localYReal r (normalized i.2)) := by
    apply Fintype.sum_equiv e.symm
    intro k
    rfl
  rw [he] at hd
  change Holds ⟨Cut.dot a bs / Old104Semantic.F,
    1 + Old104Semantic.up (CertDot.cost (b.nx*b.nb) (expected b).ma op.ma (expected b).e op.e) Old104Semantic.F⟩ _ at hd
  change Holds ⟨Cut.dot a bs / Old104Semantic.F,
    1 + Old104Semantic.up ((b.nx*b.nb:ℕ)*((expected b).e*op.ma + op.e*(expected b).ma + (expected b).e*op.e)) Old104Semantic.F⟩ _
  have eq : CertDot.cost (b.nx*b.nb) (expected b).ma op.ma (expected b).e op.e =
    ((b.nx*b.nb:ℕ):ℤ)*((expected b).e*op.ma + op.e*(expected b).ma + (expected b).e*op.e) := by
      unfold CertDot.cost
      ring
  rw [eq] at hd
  exact hd

#print axioms flatEquiv
#print axioms expected_cell
#print axioms expected_len
#print axioms initial_len
#print axioms zero_dot_of_operands
end Old104Adapter
