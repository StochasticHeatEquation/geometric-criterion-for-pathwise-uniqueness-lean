import Old104ConcreteSemanticParam
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Literal.ControlPack CertBatch CertDisc CertBoxes Unified.Local19 SHEUnified.R1 CertStream CertConversion
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

theorem literal_orders (i : Fin 35) :
    (Old104Bernstein.literalBox i).nx ∈ Cardinal.orders ∧ (Old104Bernstein.literalBox i).nb ∈ Cardinal.orders := by
  fin_cases i <;> decide +kernel

theorem same_order {i : Fin 35} {b : Joint104.Literal.Box} (hb : boxes[i.val]? = some b) :
    b.nx ∈ Cardinal.orders ∧ b.nb ∈ Cardinal.orders := by
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact literal_orders i

theorem parameter_input_same {i : Fin 35} {r : Local.Input} {row : Joint104.Bernstein.Row} {b : Joint104.Literal.Box}
    {d : Joint104.Control.Data} (P : LocalBox (box i))
    (hb : boxes[i.val]? = some b) (hr : Local.inputs[i.val]? = some r)
    (hm : Joint104.Bernstein.rows[i.val]? = some row)
    (hg : Joint104.Bernstein.Good row r b) (hs : Joint104.Control.Source r row b d)
    {start : ℕ} {raw : List (List ℕ)} {basis : List ℕ} (prod : Products start d raw basis (b.nx*b.nb))
    (u : Fin b.nx) (v : Fin b.nb) (p : Fin 5) (k : Fin 22) (j : Fin 15) (hp : start+p.val<55)
    {w : List ℤ} (hw : d.param.low[u.val*b.nb+v.val]? = some w) :
    CertDot.Holds ⟨Width.quantized (inputFor d (b.nx*b.nb) start p.val k.val j.val) w,
      parameterCharge d raw basis globalSize (b.nx*b.nb)⟩
      (convert2 P.U P.V (fun x y => samples (box i) V19Receipt.table j.val ⟨start+p.val,hp⟩ P.U P.V x y k) u.val v.val) := by
  let ex := (Old104Geometry.originAdjustment P hr hm hg).1
  let ey := (Old104Geometry.originAdjustment P hr hm hg).2.1
  have h := old_parameter_mem hs (same_order hb).1 (same_order hb).2 prod (u,v) p k j hp hw
  have e := parameter_same P hr hm hg hs (u.cast ex.symm) (v.cast ey.symm) ⟨start+p.val,hp⟩ k j
  have eu : (u.cast ex.symm).cast ex = u := Fin.ext rfl
  have ev : (v.cast ey.symm).cast ey = v := Fin.ext rfl
  change parameterValue r row b ((u.cast ex.symm).cast ex,(v.cast ey.symm).cast ey) ⟨start+p.val,hp⟩ k j = _ at e
  rw [eu,ev] at e
  rw [e] at h
  exact h

#print axioms literal_orders
#print axioms same_order
#print axioms parameter_input_same
end Old104Adapter