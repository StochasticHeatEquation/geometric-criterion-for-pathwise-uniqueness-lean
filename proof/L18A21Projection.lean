import Old104ConcreteProjected
import L18A21Real
import L35Original
noncomputable section
namespace L18Link19
open Joint104 Literal Literal.ControlPack Old104Adapter
open CertBatch CertDisc CertBoxes Unified.Local19 SHEUnified.R1
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

def prod247 : Fin 247 ≃ (Fin 13 × Fin 19) where
  toFun q := (gx q,gy q)
  invFun p := ⟨p.1.val*19+p.2.val,by omega⟩
  left_inv q := Fin.ext (grid_index q)
  right_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp [gx,gy] <;> omega

theorem norm_cast {n m : ℕ} (e : n = m) (j : Fin n) :
    normalized (j.cast e) = normalized j := by subst m; rfl

theorem project_value {i : Fin 35} {r : Local.Input} {row : Bernstein.Row} {b : Literal.Box}
    {d : Control.Data} (p : LocalBox (box i))
    (hr : Local.inputs[i.val]? = some r)
    (hm : Bernstein.rows[i.val]? = some row) (hg : Bernstein.Good row r b)
    (hs : Control.Source r row b d) (u : Fin p.U.n) (v : Fin p.V.n)
    (t : Fin 55) (k : Fin 22) (c : Fin 20) :
    oldProjectValue r b (u.cast (Old104Geometry.originAdjustment p hr hm hg).1)
      (v.cast (Old104Geometry.originAdjustment p hr hm hg).2.1) t k c =
      fit2 globalX globalBeta (tableVal V19Receipt.table (t,k) c) (p.U.point u) (p.V.point v) := by
  obtain ⟨hx,hy⟩ := Old104Geometry.originNodes p hm hg hs
  unfold oldProjectValue
  simp only [norm_cast,hx u,hy v,same_raw_table]
  refine Eq.trans ?_ (cardinal_fit globalX globalBeta (tableVal V19Receipt.table (t,k) c) (p.U.point u) (p.V.point v))
  exact Fintype.sum_equiv prod247 _ _ (fun _ => rfl)

theorem project_cells {i : Fin 35} {r : Local.Input} {row : Bernstein.Row} {b : Literal.Box}
    {d : Control.Data} (p : LocalBox (box i))
    (hr : Local.inputs[i.val]? = some r)
    (hm : Bernstein.rows[i.val]? = some row) (hg : Bernstein.Good row r b)
    (hs : Control.Source r row b d) (u : Fin p.U.n) (v : Fin p.V.n)
    {start raw basis} (prod : Products start d raw basis (b.nx*b.nb))
    (t : Fin 5) (k : Fin 22) (c : Fin 20) (hp : start+t.val < 55) :
    MatrixPass V19Receipt.table ∧
    CertDot.Holds ⟨Width.quantized (Width.rawColumn (Table.panels[start+t.val]?.getD []) k.val c.val)
      (localSite d (u.val*b.nb+v.val)).parameter,projectedCharge d raw⟩
      (fit2 globalX globalBeta (tableVal V19Receipt.table (⟨start+t.val,hp⟩,k) c)
        (p.U.point u) (p.V.point v)) := by
  refine ⟨physical_actual,?_⟩
  rw [← project_value p hr hm hg hs]
  have good : u.val*b.nb+v.val < b.nx*b.nb := by
    obtain ⟨ex,ey,_⟩ := Old104Geometry.originAdjustment p hr hm hg
    have a := Nat.mul_le_mul_right b.nb (show u.val+1 ≤ b.nx by omega)
    rw [Nat.succ_mul] at a
    omega
  exact old_project_mem hs prod.table (u.cast (Old104Geometry.originAdjustment p hr hm hg).1)
    (v.cast (Old104Geometry.originAdjustment p hr hm hg).2.1) (prod.sites _ good) t k c hp

#print axioms norm_cast
#print axioms project_value
#print axioms project_cells
end L18Link19
end
