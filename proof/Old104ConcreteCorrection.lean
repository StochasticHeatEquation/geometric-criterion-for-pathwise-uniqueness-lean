import Old104ConcreteProjected
import Old104ConcreteLowerCells
import VCPolySource
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Literal.ControlPack Joint104.Control CertBatch Unified.Local19
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option exponentiation.threshold 512

def correctionValue (r : Local.Input) (row : Joint104.Bernstein.Row) (b : Box)
    (u : Fin b.nx) (v : Fin b.nb) (p : Fin 55) (k : Fin 22) (q : Fin 9) : ℝ :=
  ∑ c : Fin 20, oldProjectValue r b u v p k c * CertStream.d (Old104Bernstein.toBox row) q.val c.val

theorem old_correction_mem {r : Local.Input} {row : Joint104.Bernstein.Row}
    {b : Box} {d : Data} (hs : Source r row b d)
    {start : ℕ} {raw : List (List ℕ)} (h : Input start raw)
    {basis : List ℕ} (u : Fin b.nx) (v : Fin b.nb)
    (good : siteTest d raw basis (u.val*b.nb+v.val)=true)
    (p : Fin 5) (k : Fin 22) (q : Fin 9) (hp : start+p.val < 55) :
    CertDot.Holds ⟨Width.quantized (localRow start p.val k.val (localSite d (u.val*b.nb+v.val)).parameter)
      ((lower d.h)[q.val]?.getD []),correctionCharge d raw (List.range (b.nx*b.nb))⟩
      (correctionValue r row b u v ⟨start+p.val,hp⟩ k q) := by
  let idx := u.val*b.nb+v.val
  let s := localSite d idx
  let a := localRow start p.val k.val s.parameter
  let w := (lower d.h)[q.val]?.getD []
  have hgood : firstPass raw s.parameter s.m1=true := by
    simp only [siteTest,ControlPack.pass,Bool.and_eq_true] at good
    exact good.2.1.1.1
  have ha : a.length=20 := by simp [a,localRow]
  have hshape := source_shapes hs
  have hq : q.val < d.h.length := by rw [hshape.2.1]; exact q.isLt
  have lw : w.length=20 := by
    unfold w lower
    rw [List.getElem?_map,List.getElem?_eq_getElem hq,Option.map_some,Option.getD_some,List.length_map]
    exact hshape.2.2.2 _ (List.getElem_mem hq)
  have hid : idx < b.nx*b.nb := flat_bound u.isLt v.isLt
  have hrow := (projection h hgood).2 p.val p.isLt k.val k.isLt
  have hr : readRow (22*p.val+k.val) (projected d raw idx)=a := hrow.1
  have hm := (maxBound (xs:=(List.range (b.nx*b.nb)).map (projected d raw)) (m:=maximum ((List.range (b.nx*b.nb)).map (projected d raw)))).mp le_rfl
  have hmem : projected d raw idx ∈ (List.range (b.nx*b.nb)).map (projected d raw) := List.mem_map.mpr ⟨idx,List.mem_range.mpr hid,rfl⟩
  have A (c : Fin 20) : CertDot.Holds ⟨a[c.val]?.getD 0,projectedCharge d raw⟩
      (oldProjectValue r b u v ⟨start+p.val,hp⟩ k c) ∧
      |a[c.val]?.getD 0| ≤ (maximum ((List.range (b.nx*b.nb)).map (projected d raw)):ℤ) := by
    have hc : c.val < (List.range 20).length := by simp
    have e : a[c.val]?.getD 0 = Width.quantized (Width.rawColumn (Table.panels[start+p.val]?.getD []) k.val c.val) s.parameter := by
      unfold a localRow
      rw [List.getElem?_map,List.getElem?_eq_getElem hc,Option.map_some,Option.getD_some,List.getElem_range]
    refine ⟨?_,?_⟩
    · rw [e]
      exact old_project_mem hs h u v good p k c hp
    · have hc' : c.val<a.length := by rw [ha]; exact c.isLt
      have hh := hm _ hmem (22*p.val+k.val) (by omega) (a[c.val]) (by rw [hr]; exact List.getElem_mem hc')
      rw [List.getElem?_eq_getElem hc',Option.getD_some,← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr hh
  have B (c : Fin 20) : CertDot.Holds ⟨w[c.val]?.getD 0,(Joint104.Control.measure d.h).e⟩
      (CertStream.d (Old104Bernstein.toBox row) q.val c.val) ∧ |w[c.val]?.getD 0| ≤ ((Joint104.Control.measure d.h).m:ℤ) := by
    exact old_h_cell hs q c ((Old104Bernstein.source_grids hs).2 q c)
  exact old_quantized_mem ha lw (fun c=>(A c).1) (fun c=>(B c).1) (fun c=>(A c).2) (fun c=>(B c).2)

#print axioms old_correction_mem
end Old104Adapter