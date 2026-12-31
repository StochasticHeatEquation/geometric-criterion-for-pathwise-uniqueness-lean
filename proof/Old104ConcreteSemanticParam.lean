import Old104ConcreteSemanticLocal
noncomputable section
namespace Old104Adapter
open Joint104.Literal CertBatch CertDisc CertBoxes Unified.Local19 SHEUnified.R1 CertStream CertConversion
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

theorem unit_norm (p : Unified.Local19.Panel) : unit p = (fun j : Fin p.n => normalized j) := by
  funext j
  simp [unit,Unified.Local19.node,normalized]

theorem column_norm_cast {n m : ℕ} (e : n=m) (j : Fin n) (k : ℕ) :
    column (fun q : Fin m => normalized q) (j.cast e) k = column (fun q : Fin n => normalized q) j k := by subst m; rfl

theorem parameter_weight_same {b : Joint104.Literal.Box} {X Y : Unified.Local19.Panel}
    (ex : X.n=b.nx) (ey : Y.n=b.nb) (u x : Fin X.n) (v y : Fin Y.n) :
    paramWeight (u.cast ex,v.cast ey) (x.cast ex,y.cast ey) = CertBatch.parameter X Y (u,v) (x,y) := by
  unfold paramWeight CertBatch.parameter
  rw [unit_norm,unit_norm]
  change column (fun q : Fin b.nx => normalized q) (x.cast ex) u.val *
    column (fun q : Fin b.nb => normalized q) (y.cast ey) v.val = _
  rw [column_norm_cast ex,column_norm_cast ey]

def localGridEquiv {n m N M : ℕ} (ex : N=n) (ey : M=m) : Fin (n*m) ≃ (Fin N × Fin M) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (finCongr ex.symm) (finCongr ey.symm))

theorem parameter_same {i : Fin 35} {r : Local.Input} {row : Joint104.Bernstein.Row} {b : Joint104.Literal.Box}
    {d : Joint104.Control.Data} (P : LocalBox (box i))
    (hr : Local.inputs[i.val]? = some r) (hm : Joint104.Bernstein.rows[i.val]? = some row)
    (hg : Joint104.Bernstein.Good row r b) (hs : Joint104.Control.Source r row b d)
    (u : Fin P.U.n) (v : Fin P.V.n) (p : Fin 55) (k : Fin 22) (j : Fin 15) :
    parameterValue r row b (u.cast (Old104Geometry.originAdjustment P hr hm hg).1,
      v.cast (Old104Geometry.originAdjustment P hr hm hg).2.1) p k j =
      convert2 P.U P.V (fun x y => samples (box i) V19Receipt.table j.val p P.U P.V x y k) u.val v.val := by
  let ex := (Old104Geometry.originAdjustment P hr hm hg).1
  let ey := (Old104Geometry.originAdjustment P hr hm hg).2.1
  let eg : Fin (b.nx*b.nb) ≃ (Fin P.U.n × Fin P.V.n) := localGridEquiv ex ey
  rw [←CertBatch.flat P.U P.V (fun x y => samples (box i) V19Receipt.table j.val p P.U P.V x y k) (u,v)]
  unfold parameterValue
  apply Fintype.sum_equiv eg
  intro q
  have hX : (eg q).1.cast ex = gridX (Nat.zero_lt_of_lt (v.cast ey).isLt) q := by apply Fin.ext; rfl
  have hY : (eg q).2.cast ey = gridY (Nat.zero_lt_of_lt (v.cast ey).isLt) q := by apply Fin.ext; rfl
  rw [←hX,←hY,field_same P hr hm hg hs,parameter_weight_same ex ey u (eg q).1 v (eg q).2]

#print axioms parameter_weight_same
#print axioms parameter_same
end Old104Adapter