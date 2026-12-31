import Old104ConcreteFieldDot
noncomputable section
namespace Old104Adapter
open Joint104.Literal Joint104.Literal.ControlPack Joint104.Control CertBatch
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option exponentiation.threshold 512

def gridX {n m : ℕ} (hm : 0 < m) (q : Fin (n*m)) : Fin n :=
  ⟨q.val/m,(Nat.div_lt_iff_lt_mul hm).mpr q.isLt⟩
def gridY {n m : ℕ} (hm : 0 < m) (q : Fin (n*m)) : Fin m := ⟨q.val%m,Nat.mod_lt _ hm⟩
theorem grid_flat {n m : ℕ} (hm : 0 < m) (q : Fin (n*m)) :
    (gridX hm q).val*m+(gridY hm q).val=q.val := by
  change q.val/m*m+q.val%m=q.val
  rw [Nat.mul_comm (q.val/m) m]
  exact Nat.div_add_mod _ _

def paramWeight {b : Box} (a i : Fin b.nx × Fin b.nb) : ℝ :=
  CertConversion.column (fun j : Fin b.nx => (1-Real.cos (Unified.Local19.angle b.nx j))/2) i.1 a.1.val *
  CertConversion.column (fun j : Fin b.nb => (1-Real.cos (Unified.Local19.angle b.nb j))/2) i.2 a.2.val

def parameterValue (r : Local.Input) (row : Joint104.Bernstein.Row) (b : Box)
    (a : Fin b.nx × Fin b.nb) (p : Fin 55) (k : Fin 22) (j : Fin 15) : ℝ :=
  ∑ q : Fin (b.nx*b.nb), fieldValue r row b (gridX (Nat.zero_lt_of_lt a.2.isLt) q)
    (gridY (Nat.zero_lt_of_lt a.2.isLt) q) p k j *
    paramWeight a (gridX (Nat.zero_lt_of_lt a.2.isLt) q,gridY (Nat.zero_lt_of_lt a.2.isLt) q)

theorem charge_symm (n : ℕ) (a b : Joint104.Control.Size) : charge n a b = charge n b a := by
  unfold charge
  congr 2
  ring

theorem old_parameter_mem {r : Local.Input} {row : Joint104.Bernstein.Row}
    {b : Box} {d : Data} (hs : Source r row b d)
    (hx : b.nx ∈ Cardinal.orders) (hy : b.nb ∈ Cardinal.orders)
    {start : ℕ} {raw : List (List ℕ)} {basis : List ℕ}
    (prod : Products start d raw basis (b.nx*b.nb))
    (a : Fin b.nx × Fin b.nb) (p : Fin 5) (k : Fin 22) (j : Fin 15) (hp : start+p.val < 55)
    {w : List ℤ} (hw : d.param.low[a.1.val*b.nb+a.2.val]? = some w) :
    CertDot.Holds ⟨Width.quantized (inputFor d (b.nx*b.nb) start p.val k.val j.val) w,
      parameterCharge d raw basis globalSize (b.nx*b.nb)⟩ (parameterValue r row b a ⟨start+p.val,hp⟩ k j) := by
  let n := b.nx*b.nb
  let cs := List.range n
  let e := charge 20 globalSize (Joint104.Control.measure d.p) + correctionCharge d raw cs
  let t := fieldSize d raw basis e cs
  let v := inputFor d n start p.val k.val j.val
  have lv : v.length=n := by simp [v,inputFor]
  have good := List.all_eq_true.mp (prod.parameter w (List.mem_of_getElem? hw)) j.val (List.mem_range.mpr j.isLt)
  have lens := (accepted (columnReady (fieldWords prod) j.isLt) good).1
  have lw : w.length=n := by
    rw [←lens]
    simp [select,stacked,n]
  have hnb : 0<b.nb := Nat.zero_lt_of_lt a.2.isLt
  have A (q : Fin n) : CertDot.Holds ⟨v[q.val]?.getD 0,t.e⟩
      (fieldValue r row b (gridX hnb q) (gridY hnb q) ⟨start+p.val,hp⟩ k j) ∧
      |v[q.val]?.getD 0| ≤ (t.m:ℤ) := by
    let x := gridX hnb q
    let y := gridY hnb q
    have eq : v[q.val]?.getD 0 = ((fieldAt d start p.val k.val q.val)[j.val]?).getD 0 := by
      unfold v inputFor
      have hq : q.val < (List.range n).length := by simp
      rw [List.getElem?_map,List.getElem?_eq_getElem hq,Option.map_some,Option.getD_some,List.getElem_range]
    have hm := old_field_mem hs prod x y p k j hp
    have eidx : x.val*b.nb+y.val=q.val := grid_flat hnb q
    dsimp only at hm
    rw [eidx] at hm
    have hrad : fieldCharge d raw basis e q.val ≤ t.e := by
      unfold t fieldSize
      exact Old104Semantic.le_fold_max _ _ _ (List.mem_map.mpr ⟨q.val,List.mem_range.mpr q.isLt,rfl⟩)
    refine ⟨?_,?_⟩
    · rw [eq]
      exact CertDot.widen (a:=⟨((fieldAt d start p.val k.val q.val)[j.val]?).getD 0,fieldCharge d raw basis e q.val⟩) (r:=t.e) hm hrad
    · have hf := (fieldBound (a:=prod) (m:=t.m)).mp (show maximum (stacked d raw basis n) ≤ t.m from le_rfl)
      have hsite := exactSite prod.table prod.amplitudes prod.heights (prod.sites _ q.isLt)
      dsimp only at hsite
      have hread : readRow (22*p.val+k.val) (siteWords d raw basis q.val) = fieldAt d start p.val k.val q.val :=
        hsite.2.2 p.val p.isLt k.val k.isLt
      have hlen : (fieldAt d start p.val k.val q.val).length=15 := by
        rw [←hread,readRow,List.length_map,hsite.1]
      have hj : j.val<(fieldAt d start p.val k.val q.val).length := by rw [hlen]; exact j.isLt
      have hc := hf q.val q.isLt p.val p.isLt k.val k.isLt _ (List.getElem_mem hj)
      rw [eq,List.getElem?_eq_getElem hj,Option.getD_some,←Int.natCast_natAbs]
      exact Int.ofNat_le.mpr hc
  have B (q : Fin n) : CertDot.Holds ⟨w[q.val]?.getD 0,d.param.e⟩
      (paramWeight a (gridX hnb q,gridY hnb q)) ∧ |w[q.val]?.getD 0| ≤ (d.param.ma.toNat:ℤ) := by
    have hb := old_parameter_weight hs hx hy a (gridX hnb q,gridY hnb q)
    rw [hw,Option.getD_some,grid_flat] at hb
    have hn : 0 ≤ d.param.ma := (abs_nonneg _).trans hb.2
    rw [Int.toNat_of_nonneg hn]
    exact hb
  have hd := old_quantized_mem lv lw (fun q=>(A q).1) (fun q=>(B q).1) (fun q=>(A q).2) (fun q=>(B q).2)
  -- The original parameter charge lists weights first, opposite the raw dot.
  unfold parameterCharge
  change CertDot.Holds ⟨Width.quantized v w,charge n ⟨d.param.e,d.param.ma.toNat⟩ t⟩ _
  rw [←charge_symm n t ⟨d.param.e,d.param.ma.toNat⟩]
  exact hd

#print axioms grid_flat
#print axioms old_parameter_mem
end Old104Adapter