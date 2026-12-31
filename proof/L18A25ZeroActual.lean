import L18A25ZeroOuter
import L18A21RawZero
noncomputable section
namespace L18Link19
open Joint104 Joint104.Literal Joint104.Literal.Cardinal Joint104.Control
open CertDot CertConversion CertBoxes CertDisc Unified.Local19 Old104Adapter Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 250000
set_option profiler true
set_option exponentiation.threshold 512

theorem zero_orders {i : Fin 35} (o : Origin i) : o.b.nx ∈ orders ∧ o.b.nb ∈ orders := by
  rw [(same_parameters o).2.2]
  -- The existing exact literal finite box list; only the order columns read.
  fin_cases i <;> decide +kernel

theorem convert_phys_eq {i : Fin 35} (o : Origin i) (j : Fin 15)
    (u : Fin o.b.nx) (v : Fin o.b.nb) :
    (∑ s : Fin o.b.nx × Fin o.b.nb,
      (column normalized s.1 u.val * column normalized s.2 v.val) *
      CertStream.row (Old104Bernstein.toBox o.row) j 0
        (localXReal o.r (normalized s.1)) (localYReal o.r (normalized s.2))) =
      zeroHeight i j u.val v.val := by
  obtain ⟨hx,hy,_⟩ := locked_adjust o
  have nodes := locked_points o
  let ex : Fin o.b.nx ≃ Fin (localBox21 i).U.n := finCongr hx.symm
  let ey : Fin o.b.nb ≃ Fin (localBox21 i).V.n := finCongr hy.symm
  let e := Equiv.prodCongr ex ey
  unfold zeroHeight convert2 convertRow
  simp_rw [Finset.sum_mul]
  rw [← Fintype.sum_prod_type (fun p : Fin (localBox21 i).U.n × Fin (localBox21 i).V.n =>
    CertStream.row (box i) j 0 ((localBox21 i).U.point p.1) ((localBox21 i).V.point p.2) *
    column (unit (localBox21 i).V) p.2 v.val * column (unit (localBox21 i).U) p.1 u.val)]
  apply Fintype.sum_equiv e
  intro s
  have vx : (ex s.1).val = s.1.val := rfl
  have vy : (ey s.2).val = s.2.val := rfl
  have nx : normalized (ex s.1) = normalized s.1 := by
    unfold normalized
    rw [vx,hx]
  have ny : normalized (ey s.2) = normalized s.2 := by
    unfold normalized
    rw [vy,hy]
  have h1 : localXReal o.r (normalized s.1) = (localBox21 i).U.point (ex s.1) := by
    rw [← (nodes.1 (ex s.1)),nx]
  have h2 : localYReal o.r (normalized s.2) = (localBox21 i).V.point (ey s.2) := by
    rw [← (nodes.2 (ey s.2)),ny]
  rw [Old104Geometry.rowBox o.hm,h1,h2]
  have aux (p : Unified.Local19.Panel) {n : ℕ} (hn : p.n=n) (s : Fin n) (k : ℕ) :
      column normalized s k = column (unit p) (s.cast hn.symm) k := by
    subst n
    have he : unit p = normalized := by
      funext q
      unfold unit Unified.Local19.node normalized
      ring
    rw [he]
    rfl
  have hcx := aux (localBox21 i).U hx s.1 u.val
  have hcy := aux (localBox21 i).V hy s.2 v.val
  change column normalized s.1 u.val = column (unit (localBox21 i).U) (ex s.1) u.val at hcx
  change column normalized s.2 v.val = column (unit (localBox21 i).V) (ey s.2) v.val at hcy
  rw [hcx,hcy,show (e s).1 = ex s.1 from rfl,show (e s).2 = ey s.2 from rfl]
  ring

theorem direct_cap (z : Cut.Data) {r : Local.Input} {b : Joint104.Literal.Box} {l : Lanes.Leaf} (hv : Cut.Valid z r b l)
    (j : Fin 15) (k : Fin (b.nx*b.nb)) :
    |((z.b[j.val]?.getD [])[k.val]?).getD 0| ≤ z.mb := by
  have hs := hv.1
  simp only [Cut.shape,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at hs
  have hl : z.b.length=15 := by tauto
  have hj : j.val<z.b.length := by rw [hl]; exact j.isLt
  have hsize : Cut.sizeOK (b.nx*b.nb) z.mb z.b[j.val] = true := by
    have h : ∀ c ∈ z.b, Cut.sizeOK (b.nx*b.nb) z.mb c = true := by tauto
    exact h _ (List.getElem_mem hj)
  simp only [Cut.sizeOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at hsize
  have hk : k.val<z.b[j.val].length := by rw [hsize.1]; exact k.isLt
  rw [List.getElem?_eq_getElem hj,Option.getD_some,List.getElem?_eq_getElem hk,Option.getD_some,abs_le]
  exact hsize.2 _ (List.getElem_mem hk)

theorem compact_cap (z : Transform.Input) {r : Local.Input} {b : Joint104.Literal.Box} {l : Lanes.Leaf} (hv : Transform.Valid z r b l)
    (j : Fin 15) (k : Fin (b.nx*b.nb)) :
    |(((Control.compact z).low[j.val]?.getD [])[k.val]?).getD 0| ≤ z.mb := by
  have hs := hv.1
  simp only [Transform.header,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at hs
  have hl : z.v.length=b.nx*b.nb := by tauto
  have hb : Transform.bounded z = true := by tauto
  simp only [Transform.bounded,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hb
  have hk : k.val < z.v.length := by rw [hl]; exact k.isLt
  simp only [Control.compact,List.getElem?_map,List.getElem?_eq_getElem (show j.val < (List.range 15).length by simpa using j.isLt),Option.map_some,Option.getD_some,List.getElem_range]
  rw [List.getElem?_eq_getElem hk,Option.map_some,Option.getD_some,←Int.natCast_natAbs]
  exact hb.2 _ (List.getElem_mem hk) _ (List.mem_range.mpr j.isLt)

theorem corrected_is_dot (vs ws : List ℕ) (j : ℕ) :
    (Transform.corrected j vs ws).sum =
      Cut.dot (ws.map (fun w : ℕ => Int.ofNat w-2^240)) (vs.map (fun v => (Block.digit v j:ℤ)-2^230)) := by
  induction vs generalizing ws with
  | nil => cases ws <;> rfl
  | cons x vs ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      simp only [Transform.corrected,List.zip_cons_cons,List.map_cons,List.sum_cons,Cut.dot]
      rw [← ih ws]
      rfl

theorem actual_zero_inputs {i : Fin 35} (o : Origin i) : ZeroInputs o := by
  obtain ⟨hx,hy⟩ := zero_orders o
  constructor
  · intro z hw hs hv _ j hj u hu v hv'
    let J : Fin 15 := ⟨j,hj⟩
    let U : Fin o.b.nx := ⟨u,hu⟩
    let V : Fin o.b.nb := ⟨v,hv'⟩
    have H := zero_dot_of_operands o.src hs hx hy J U V (direct_cap z hv J)
    rw [convert_phys_eq o J U V,← hw] at H
    exact H
  · intro z hw hs hv _ j hj u hu v hv'
    let J : Fin 15 := ⟨j,hj⟩
    let U : Fin o.b.nx := ⟨u,hu⟩
    let V : Fin o.b.nb := ⟨v,hv'⟩
    have H := zero_dot_of_operands o.src hs hx hy J U V (compact_cap z hv J)
    rw [convert_phys_eq o J U V,← hw] at H
    have hh := hv.1
    simp only [Transform.header,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at hh
    have hl : z.v.length = o.b.nx*o.b.nb := by tauto
    have ho : z.outputs.length = o.b.nx*o.b.nb := by tauto
    have hi : u*o.b.nb+v < z.outputs.length := by rw [ho]; exact flat_bound hu hv'
    unfold rawCompact
    simp only [List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
    rw [corrected_is_dot]
    simpa only [U,V,J,Cardinal.unpack,Control.compact,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,List.getElem?_eq_getElem (show j < (List.range 15).length by simpa using hj),List.getElem_range,
      Transform.allowance,hl,mul_comm z.f] using H

#print axioms convert_phys_eq
#print axioms direct_cap
#print axioms compact_cap
#print axioms corrected_is_dot
#print axioms actual_zero_inputs
end L18Link19
