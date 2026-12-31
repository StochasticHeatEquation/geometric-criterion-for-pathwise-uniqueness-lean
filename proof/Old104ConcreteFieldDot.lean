import Old104ConcreteMixedSmall
import Old104ConcreteFieldMap
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Literal.ControlPack Joint104.Control CertBatch
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option exponentiation.threshold 512

def fieldValue (r : Local.Input) (row : Joint104.Bernstein.Row) (b : Box)
    (u : Fin b.nx) (v : Fin b.nb) (p : Fin 55) (k : Fin 22) (j : Fin 15) : ℝ :=
  ∑ q : Fin 17, mixedValue r row b u v p k q *
      CertBatch.w j (localXReal r (normalized u)) (localYReal r (normalized v)) (fieldKey q)

theorem mixed_read {d : Data} {start : ℕ} {raw : List (List ℕ)} {basis : List ℕ} {count : ℕ}
    (prod : Products start d raw basis count) {idx : ℕ} (hc : idx<count) (p : Fin 5) (k : Fin 22) :
    readRow (22*p.val+k.val) (subtract (localSite d idx) raw (fresh d basis)) =
      fieldRow (localSite d idx) start p.val k.val (ControlPack.unshifted (start+p.val) k.val d.p) := by
  have good := prod.sites idx hc
  simp only [siteTest,ControlPack.pass,Bool.and_eq_true] at good
  obtain ⟨_,⟨⟨⟨h1,h2⟩,h3⟩,h4⟩⟩ := good
  let s := localSite d idx
  have one := projection prod.table h1
  have two := exactRows one.1 h2
  have base := basisProduct prod.amplitudes prod.heights
  have three := join_ok base.1 (padded two.1) h3
  have hh : 22*p.val+k.val < 110 := by omega
  have h := (three.2 _ hh).1
  rw [padRow hh,(two.2 _ hh).1,(one.2 p.val p.isLt k.val k.isLt).1,(base.2 p.val p.isLt k.val k.isLt).1] at h
  exact h

theorem old_field_mem {r : Local.Input} {row : Joint104.Bernstein.Row}
    {b : Box} {d : Data} (hs : Source r row b d)
    {start : ℕ} {raw : List (List ℕ)} {basis : List ℕ}
    (prod : Products start d raw basis (b.nx*b.nb))
    (u : Fin b.nx) (v : Fin b.nb) (p : Fin 5) (k : Fin 22) (j : Fin 15) (hp : start+p.val < 55) :
    let e := charge 20 globalSize (Joint104.Control.measure d.p) + correctionCharge d raw (List.range (b.nx*b.nb))
    CertDot.Holds ⟨((fieldAt d start p.val k.val (u.val*b.nb+v.val))[j.val]?).getD 0,
      fieldCharge d raw basis e (u.val*b.nb+v.val)⟩
      (fieldValue r row b u v ⟨start+p.val,hp⟩ k j) := by
  let idx := u.val*b.nb+v.val
  let s := localSite d idx
  let a := fieldRow s start p.val k.val (ControlPack.unshifted (start+p.val) k.val d.p)
  let M := (d.maps[idx]?).getD []
  let w := (lower M)[j.val]?.getD []
  let mixed := subtract s raw (fresh d basis)
  let e := charge 20 globalSize (Joint104.Control.measure d.p) + correctionCharge d raw (List.range (b.nx*b.nb))
  have hid : idx<b.nx*b.nb := flat_bound u.isLt v.isLt
  have ga := row_length hs start p.val k.val idx
  have la : a.length=17 := ga
  obtain ⟨he,hok⟩ := old_map_eq hs u v
  have hDim : M.length=15 ∧ ∀ col ∈ M, col.length=17 := by
    rw [show M=(Upstream.boxMatrix r (Cardinal.node b.nx u.val) (Cardinal.node b.nb v.val)).2 from he]
    exact Upstream.dimensions _
  have hj : j.val<M.length := by rw [hDim.1]; exact j.isLt
  have lw : w.length=17 := by
    unfold w lower
    rw [List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some,List.length_map]
    exact hDim.2 _ (List.getElem_mem hj)
  have hr : readRow (22*p.val+k.val) mixed=a := mixed_read prod hid p k
  have hm := (peakBound (xs:=mixed) (m:=peak mixed)).mp le_rfl
  have A (q : Fin 17) : CertDot.Holds ⟨a[q.val]?.getD 0,e⟩
      (mixedValue r row b u v ⟨start+p.val,hp⟩ k q) ∧ |a[q.val]?.getD 0| ≤ (peak mixed:ℤ) := by
    refine ⟨old_mixed_mem hs prod.table prod.amplitudes u v (prod.sites _ hid) p k q hp,?_⟩
    have hq : q.val<a.length := by rw [la]; exact q.isLt
    have hcap := hm (22*p.val+k.val) (by omega) (a[q.val]) (by rw [hr]; exact List.getElem_mem hq)
    rw [List.getElem?_eq_getElem hq,Option.getD_some,←Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hcap
  have B (q : Fin 17) := old_map_cell hs u v j q
  have hc : ((fieldAt d start p.val k.val idx)[j.val]?).getD 0 = Width.quantized a w := by
    unfold fieldAt calculate w
    have hj' : j.val<(lower M).length := by simp [lower,hDim.1]
    change ((List.map (Width.quantized a) (lower M))[j.val]?).getD 0 = _
    rw [List.getElem?_map,List.getElem?_eq_getElem hj',Option.map_some,Option.getD_some]
    rfl
  dsimp only
  change CertDot.Holds ⟨((fieldAt d start p.val k.val idx)[j.val]?).getD 0,_⟩ _
  rw [hc]
  exact old_quantized_mem la lw (fun q=>(A q).1) (fun q=>(B q).1) (fun q=>(A q).2) (fun q=>(B q).2)

#print axioms mixed_read
#print axioms old_field_mem
end Old104Adapter