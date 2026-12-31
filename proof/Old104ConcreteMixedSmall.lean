import Old104ConcreteBase
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Literal.ControlPack Joint104.Control CertBatch Unified.Local19
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

def mixedValue (r : Local.Input) (row : Joint104.Bernstein.Row) (b : Box)
    (u : Fin b.nx) (v : Fin b.nb) (p : Fin 55) (k : Fin 22) (q : Fin 17) : ℝ :=
  baseValue row p k q - if hq : q.val < 9 then correctionValue r row b u v p k ⟨q.val,hq⟩ else 0

theorem row_length {r : Local.Input} {row : Joint104.Bernstein.Row}
    {b : Box} {d : Data} (hs : Source r row b d) (start p k idx : ℕ) :
    (fieldRow (localSite d idx) start p k (ControlPack.unshifted (start+p) k d.p)).length=17 := by
  have hh := source_shapes hs
  simp [fieldRow,ControlPack.unshifted,calculate,localSite,lower,hh.1,hh.2.1]

theorem zip_sub_cell {a cs : List ℤ} {q : ℕ} {R T : ℤ} {x y : ℝ}
    (ha : q<a.length) (hc : q<cs.length)
    (hx : CertDot.Holds ⟨a[q]?.getD 0,R⟩ x)
    (hy : CertDot.Holds ⟨cs[q]?.getD 0,T⟩ y) :
    CertDot.Holds ⟨((List.zipWith (·-·) a cs)[q]?).getD 0,R+T⟩ (x-y) := by
  have hw : q<(List.zipWith (·-·) a cs).length := by simp [ha,hc]
  have eq : ((List.zipWith (·-·) a cs)[q]?).getD 0 = a[q]?.getD 0 - cs[q]?.getD 0 := by
    rw [List.getElem?_eq_getElem hw,Option.getD_some,List.getElem_zipWith,
      List.getElem?_eq_getElem ha,Option.getD_some,List.getElem?_eq_getElem hc,Option.getD_some]
  have hsub := CertDot.sub_mem (a:=⟨a[q]?.getD 0,R⟩) (b:=⟨cs[q]?.getD 0,T⟩) hx hy
  rw [eq]
  exact hsub
theorem padded_cell {cs : List ℤ} (lc : cs.length=9) (q : Fin 17) (R : ℤ)
    (hR : 0 ≤ R) (f : Fin 9 → ℝ)
    (hm : ∀ j : Fin 9, CertDot.Holds ⟨cs[j.val]?.getD 0,R⟩ (f j)) :
    CertDot.Holds ⟨((cs ++ List.replicate 8 (0:ℤ))[q.val]?).getD 0,R⟩
      (if hq : q.val<9 then f ⟨q.val,hq⟩ else 0) := by
  by_cases hq : q.val<9
  · rw [dite_eq_left hq,List.getElem?_append_left (by rwa [lc])]
    exact hm ⟨q.val,hq⟩
  · rw [dite_eq_right hq,List.getElem?_append_right (by rw [lc]; omega),List.getElem?_replicate]
    split <;> simp [CertDot.Holds,hR,show (0:ℝ) ≤ R by exact_mod_cast hR]
theorem old_mixed_mem {r : Local.Input} {row : Joint104.Bernstein.Row}
    {b : Box} {d : Data} (hs : Source r row b d)
    {start : ℕ} {raw : List (List ℕ)} (h : Input start raw)
    {basis : List ℕ} (hb : sourceBasis start basis)
    (u : Fin b.nx) (v : Fin b.nb)
    (good : siteTest d raw basis (u.val*b.nb+v.val)=true)
    (p : Fin 5) (k : Fin 22) (q : Fin 17) (hp : start+p.val < 55) :
    CertDot.Holds ⟨((fieldRow (localSite d (u.val*b.nb+v.val)) start p.val k.val
      (ControlPack.unshifted (start+p.val) k.val d.p))[q.val]?).getD 0,
      charge 20 globalSize (Joint104.Control.measure d.p) + correctionCharge d raw (List.range (b.nx*b.nb))⟩
      (mixedValue r row b u v ⟨start+p.val,hp⟩ k q) := by
  let s := localSite d (u.val*b.nb+v.val)
  let a := ControlPack.unshifted (start+p.val) k.val d.p
  let cs := calculate (localRow start p.val k.val s.parameter) s.derivative
  let cc := cs ++ List.replicate 8 (0:ℤ)
  let R := correctionCharge d raw (List.range (b.nx*b.nb))
  have hh := source_shapes hs
  have la : a.length=17 := by simp [a,ControlPack.unshifted,calculate,lower,hh.1]
  have lc : cs.length=9 := by simp [cs,calculate,s,localSite,lower,hh.2.1]
  have lcc : cc.length=17 := by simp [cc,lc]
  have lb : q.val<a.length := by rw [la]; exact q.isLt
  have lcc' : q.val<cc.length := by rw [lcc]; exact q.isLt
  have hm (j : Fin 9) : CertDot.Holds ⟨cs[j.val]?.getD 0,R⟩ (correctionValue r row b u v ⟨start+p.val,hp⟩ k j) := by
    have he : cs[j.val]?.getD 0 = Width.quantized (localRow start p.val k.val s.parameter) ((lower d.h)[j.val]?.getD []) := by
      unfold cs calculate s localSite
      have hj : j.val < (lower d.h).length := by simp [lower,hh.2.1]
      rw [List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]
      rfl
    rw [he]
    exact old_correction_mem hs h u v good p k j hp
  have h0 := hm ⟨0,by decide⟩
  have hn : (0:ℝ) ≤ R := (abs_nonneg _).trans h0
  have hR : 0 ≤ R := by exact_mod_cast hn
  have hc := padded_cell lc q R hR _ hm
  have hb' := old_base_mem hs hb p k q hp
  exact zip_sub_cell lb lcc' hb' hc
#print axioms zip_sub_cell
#print axioms padded_cell
#print axioms row_length
#print axioms old_mixed_mem
end Old104Adapter