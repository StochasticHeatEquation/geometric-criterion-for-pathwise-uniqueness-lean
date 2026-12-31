import Old104ConcreteCorrection
import Old104ConcreteBasisPacked
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Literal.ControlPack Joint104.Control CertBatch Unified.Local19
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option exponentiation.threshold 512

def baseValue (row : Joint104.Bernstein.Row) (p : Fin 55) (k : Fin 22) (q : Fin 17) : ℝ :=
  ∑ c : Fin 20, b19 (p,k) c * CertStream.B (Old104Bernstein.toBox row) q.val c.val

theorem old_base_mem {r : Local.Input} {row : Joint104.Bernstein.Row}
    {b : Box} {d : Data} (hs : Source r row b d)
    {start : ℕ} {basis : List ℕ} (h : sourceBasis start basis)
    (p : Fin 5) (k : Fin 22) (q : Fin 17) (hp : start+p.val < 55) :
    CertDot.Holds ⟨((ControlPack.unshifted (start+p.val) k.val d.p)[q.val]?).getD 0,
      charge 20 globalSize (Joint104.Control.measure d.p)⟩
      (baseValue row ⟨start+p.val,hp⟩ k q) := by
  let a := readRow (22*p.val+k.val) basis
  let w := (lower d.p)[q.val]?.getD []
  have ha : a.length=20 := by simp [a,readRow,h.1]
  have hshape := source_shapes hs
  have hq : q.val < d.p.length := by rw [hshape.1]; exact q.isLt
  have lw : w.length=20 := by
    unfold w lower
    rw [List.getElem?_map,List.getElem?_eq_getElem hq,Option.map_some,Option.getD_some,List.length_map]
    exact hshape.2.2.1 _ (List.getElem_mem hq)
  have e : ((ControlPack.unshifted (start+p.val) k.val d.p)[q.val]?).getD 0 = Width.quantized a w := by
    have hq' : q.val < (lower d.p).length := by simpa [lower] using hq
    unfold ControlPack.unshifted calculate w
    rw [List.getElem?_map,List.getElem?_eq_getElem hq',Option.map_some,Option.getD_some,← h.2.2 p.val p.isLt k.val k.isLt]
    rfl
  let pp : Fin 55 := ⟨start+p.val,hp⟩
  have A (c : Fin 20) : CertDot.Holds ⟨a[c.val]?.getD 0,globalSize.e⟩ (b19 (pp,k) c) ∧
      |a[c.val]?.getD 0| ≤ (globalSize.m:ℤ) := by
    have hc := old_basis_cell_local pp k c
    have hg := old_basis_global_caps pp
    have he := old_basis_center start basis h p k c hp
    change a[c.val]?.getD 0 = _ at he
    have hW := CertDot.widen (r:=globalSize.e) hc.1 hg.1
    have hM := hc.2.trans hg.2
    rw [he]
    refine ⟨?_,?_⟩
    · exact hW
    · rw [←Int.natCast_natAbs]
      exact Int.ofNat_le.mpr hM
  have B (c : Fin 20) : CertDot.Holds ⟨w[c.val]?.getD 0,(Joint104.Control.measure d.p).e⟩
      (CertStream.B (Old104Bernstein.toBox row) q.val c.val) ∧ |w[c.val]?.getD 0| ≤ ((Joint104.Control.measure d.p).m:ℤ) := by
    exact old_p_cell hs q c ((Old104Bernstein.source_grids hs).1 q c)
  rw [e]
  exact old_quantized_mem ha lw (fun c=>(A c).1) (fun c=>(B c).1) (fun c=>(A c).2) (fun c=>(B c).2)

#print axioms old_base_mem
end Old104Adapter