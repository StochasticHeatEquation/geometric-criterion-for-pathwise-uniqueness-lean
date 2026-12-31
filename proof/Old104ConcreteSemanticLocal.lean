import Old104ConcreteParamDot
import L18A21RawTable
import L35Original
noncomputable section
namespace Old104Adapter
open Joint104.Literal CertBatch CertDisc CertBoxes Unified.Local19 SHEUnified.R1 CertZero CertStream
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

def projEquiv : Fin 247 ≃ (Fin 13 × Fin 19) where
  toFun q := (gx q,gy q)
  invFun p := ⟨p.1.val*19+p.2.val,by omega⟩
  left_inv q := Fin.ext (grid_index q)
  right_inv p := by apply Prod.ext <;> apply Fin.ext <;> dsimp [gx,gy] <;> omega

theorem norm_fin_cast {n m : ℕ} (e : n=m) (j : Fin n) : normalized (j.cast e)=normalized j := by subst m; rfl

theorem project_same {i : Fin 35} {r : Local.Input} {row : Joint104.Bernstein.Row} {b : Joint104.Literal.Box}
    {d : Joint104.Control.Data} (P : LocalBox (box i))
    (hr : Local.inputs[i.val]? = some r) (hm : Joint104.Bernstein.rows[i.val]? = some row)
    (hg : Joint104.Bernstein.Good row r b) (hs : Joint104.Control.Source r row b d)
    (u : Fin P.U.n) (v : Fin P.V.n) (p : Fin 55) (k : Fin 22) (c : Fin 20) :
    oldProjectValue r b (u.cast (Old104Geometry.originAdjustment P hr hm hg).1)
      (v.cast (Old104Geometry.originAdjustment P hr hm hg).2.1) p k c =
      fit2 globalX globalBeta (tableVal V19Receipt.table (p,k) c) (P.U.point u) (P.V.point v) := by
  obtain ⟨hx,hy⟩ := Old104Geometry.originNodes P hm hg hs
  unfold oldProjectValue
  simp only [norm_fin_cast,hx u,hy v,L18Link19.same_raw_table]
  refine Eq.trans ?_ (cardinal_fit globalX globalBeta (tableVal V19Receipt.table (p,k) c) (P.U.point u) (P.V.point v))
  exact Fintype.sum_equiv projEquiv _ _ (fun _ => rfl)

theorem base_same {i : Fin 35} {row : Joint104.Bernstein.Row}
    (hm : Joint104.Bernstein.rows[i.val]? = some row) (p : Fin 55) (k : Fin 22) (q : Fin 17) :
    baseValue row p k q = bernsteinValue (N:=19) (at19 (CertStream.B (box i) q.val)) (amplitudeNode p k) := by
  unfold baseValue bernsteinValue b19 valAt at19
  rw [Old104Geometry.rowBox hm]
  exact Finset.sum_congr rfl (fun c _ => mul_comm _ _)

theorem correction_same {i : Fin 35} {r : Local.Input} {row : Joint104.Bernstein.Row} {b : Joint104.Literal.Box}
    {d : Joint104.Control.Data} (P : LocalBox (box i))
    (hr : Local.inputs[i.val]? = some r) (hm : Joint104.Bernstein.rows[i.val]? = some row)
    (hg : Joint104.Bernstein.Good row r b) (hs : Joint104.Control.Source r row b d)
    (u : Fin P.U.n) (v : Fin P.V.n) (p : Fin 55) (k : Fin 22) (q : Fin 9) :
    correctionValue r row b (u.cast (Old104Geometry.originAdjustment P hr hm hg).1)
      (v.cast (Old104Geometry.originAdjustment P hr hm hg).2.1) p k q =
      readColumns V19Receipt.table p k (at19 (CertStream.d (box i) q.val)) (P.U.point u) (P.V.point v) := by
  unfold correctionValue readColumns at19
  rw [Old104Geometry.rowBox hm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [project_same P hr hm hg hs]
  exact mul_comm _ _

theorem mixed_same {i : Fin 35} {r : Local.Input} {row : Joint104.Bernstein.Row} {b : Joint104.Literal.Box}
    {d : Joint104.Control.Data} (P : LocalBox (box i))
    (hr : Local.inputs[i.val]? = some r) (hm : Joint104.Bernstein.rows[i.val]? = some row)
    (hg : Joint104.Bernstein.Good row r b) (hs : Joint104.Control.Source r row b d)
    (u : Fin P.U.n) (v : Fin P.V.n) (p : Fin 55) (k : Fin 22) (q : Fin 17) :
    mixedValue r row b (u.cast (Old104Geometry.originAdjustment P hr hm hg).1)
      (v.cast (Old104Geometry.originAdjustment P hr hm hg).2.1) p k q =
      readF (box i) V19Receipt.table p k (P.U.point u) (P.V.point v) q.val := by
  unfold mixedValue readF
  rw [base_same hm]
  by_cases hq : q.val<9
  · rw [dite_eq_left hq,ite_eq_left hq,correction_same P hr hm hg hs]
  · rw [dite_eq_right hq,ite_eq_right hq,sub_zero,value_curve]

def fieldEquiv : Fin 17 ≃ CertBatch.Q where
  toFun := fieldKey
  invFun q := ⟨CertBatch.key q, by cases q with | inl j => exact j.isLt.trans (by decide) | inr j => change 9+j.val<17; omega⟩
  left_inv q := Fin.ext (fieldKey_eq q)
  right_inv q := by
    cases q with
    | inl j => simp [fieldKey,CertBatch.key,j.isLt]
    | inr j => simp [fieldKey,CertBatch.key,show ¬9+j.val<9 by omega]

theorem field_same {i : Fin 35} {r : Local.Input} {row : Joint104.Bernstein.Row} {b : Joint104.Literal.Box}
    {d : Joint104.Control.Data} (P : LocalBox (box i))
    (hr : Local.inputs[i.val]? = some r) (hm : Joint104.Bernstein.rows[i.val]? = some row)
    (hg : Joint104.Bernstein.Good row r b) (hs : Joint104.Control.Source r row b d)
    (u : Fin P.U.n) (v : Fin P.V.n) (p : Fin 55) (k : Fin 22) (j : Fin 15) :
    fieldValue r row b (u.cast (Old104Geometry.originAdjustment P hr hm hg).1)
      (v.cast (Old104Geometry.originAdjustment P hr hm hg).2.1) p k j =
      samples (box i) V19Receipt.table j.val p P.U P.V u v k := by
  obtain ⟨hx,hy⟩ := Old104Geometry.originNodes P hm hg hs
  unfold fieldValue
  simp only [norm_fin_cast,hx u,hy v,mixed_same P hr hm hg hs]
  unfold samples CertStream.node
  rw [←CertBatch.rowDot (fun _ => readF (box i) V19Receipt.table p k) j (amplitudeNode p k)]
  apply Fintype.sum_equiv fieldEquiv
  intro q
  simp only [fieldEquiv,Equiv.coe_fn_mk,fieldKey_eq]

#print axioms project_same
#print axioms base_same
#print axioms correction_same
#print axioms mixed_same
#print axioms field_same
end Old104Adapter