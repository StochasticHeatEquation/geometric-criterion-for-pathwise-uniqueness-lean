import Old104ConcreteRawTable
import Unified.Joint104.ControlCircuit
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Literal.ControlPack Joint104.Control CertBatch Unified.Local19
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option exponentiation.threshold 512

def gx (q : Fin 247) : Fin 13 := ⟨q.val/19,by omega⟩
def gy (q : Fin 247) : Fin 19 := ⟨q.val%19,by omega⟩
theorem grid_index (q : Fin 247) : (gx q).val*19+(gy q).val=q.val := by
  change q.val/19*19+q.val%19=q.val
  omega

def oldProjectValue (r : Local.Input) (b : Box) (u : Fin b.nx) (v : Fin b.nb)
    (p : Fin 55) (k : Fin 22) (c : Fin 20) : ℝ :=
  ∑ q : Fin 247, tableVal oldTable (p,k) c (gx q) (gy q) *
    (globalX.cardinal (localXReal r (normalized u)) (gx q) *
      globalBeta.cardinal (localYReal r (normalized v)) (gy q))

/-- Actual old packed projection at the same physical local and global nodes. -/
theorem old_project_mem {r : Local.Input} {row : Joint104.Bernstein.Row}
    {b : Box} {d : Data} (hs : Source r row b d)
    {start : ℕ} {raw : List (List ℕ)} (h : Input start raw)
    {basis : List ℕ} (u : Fin b.nx) (v : Fin b.nb)
    (good : siteTest d raw basis (u.val*b.nb+v.val)=true)
    (p : Fin 5) (k : Fin 22) (c : Fin 20) (hp : start+p.val < 55) :
    CertDot.Holds ⟨Width.quantized (Width.rawColumn (Table.panels[start+p.val]?.getD []) k.val c.val)
      (localSite d (u.val*b.nb+v.val)).parameter,projectedCharge d raw⟩
      (oldProjectValue r b u v ⟨start+p.val,hp⟩ k c) := by
  let a := Width.rawColumn (Table.panels[start+p.val]?.getD []) k.val c.val
  let w := (localSite d (u.val*b.nb+v.val)).parameter
  have hgood : firstPass raw w (localSite d (u.val*b.nb+v.val)).m1=true := by
    simp only [siteTest,ControlPack.pass,Bool.and_eq_true] at good
    exact good.2.1.1.1
  have hc : c.val < raw.length := by rw [(extent h).1]; exact c.isLt
  have hraw := (extent h).2 _ (List.getElem_mem hc)
  have hw := (accepted hraw.2 (List.all_eq_true.mp hgood _ (List.getElem_mem hc))).1
  have lw : w.length=247 := hw.symm.trans hraw.1
  have la : a.length=247 := old_raw_len _ _ _
  have ha (q : Fin 247) := old_raw_operand start h p k c (gx q) (gy q) hp
  have hb (q : Fin 247) := old_interp_operand hs u v (gx q) (gy q)
  have A (q : Fin 247) : CertDot.Holds ⟨a[q.val]?.getD 0,0⟩
      (tableVal oldTable (⟨start+p.val,hp⟩,k) c (gx q) (gy q)) ∧ |a[q.val]?.getD 0| ≤ (maximum raw:ℤ) := by
    simpa only [grid_index,a] using ha q
  have B (q : Fin 247) : CertDot.Holds ⟨w[q.val]?.getD 0,(measure d.weights).e⟩
      (globalX.cardinal (localXReal r (normalized u)) (gx q) *
        globalBeta.cardinal (localYReal r (normalized v)) (gy q)) ∧ |w[q.val]?.getD 0| ≤ ((measure d.weights).m:ℤ) := by
    simpa only [grid_index,w,localSite,Joint104.Control.measure] using hb q
  exact old_quantized_mem la lw (fun q=>(A q).1) (fun q=>(B q).1) (fun q=>(A q).2) (fun q=>(B q).2)

#print axioms old_project_mem
end Old104Adapter