import Old104ConcreteSource
import Old104ConcreteInterpolation
import Old104ConcreteKronecker
noncomputable section
namespace Old104Adapter
open Joint104.Literal.Cardinal
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed Unified.Local19
set_option maxRecDepth 2048
set_option maxHeartbeats 450000

abbrev CP := Bool × OldI

def cardDefault : CP := (false,Joint104.Literal.Fixed.point 0)

def pairProduct (a b : List (List CP)) : List (List OldI) :=
  a.flatMap fun s => b.map fun t =>
    s.flatMap fun x => t.map fun y => Joint104.Literal.Fixed.mul x.2 y.2

theorem pair_row (a b : List (List CP)) {i j : ℕ} (hi : i<a.length) (hj : j<b.length) :
    (pairProduct a b)[i*b.length+j]?.getD [] =
      a[i].flatMap (fun x => b[j].map fun y => Joint104.Literal.Fixed.mul x.2 y.2) := by
  unfold pairProduct
  rw [flat_get a (fun s => b.map fun t => s.flatMap fun x => t.map fun y => Joint104.Literal.Fixed.mul x.2 y.2)
    b.length (by intro s hs; simp) hi hj,List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]

theorem pair_row_mem (a b : List (List CP)) {i j : ℕ} (hi : i<a.length) (hj : j<b.length) :
    ((pairProduct a b)[i*b.length+j]?.getD []) ∈ pairProduct a b := by
  rw [pair_row a b hi hj]
  exact List.mem_flatMap.mpr ⟨a[i],List.getElem_mem hi,List.mem_map.mpr ⟨b[j],List.getElem_mem hj,rfl⟩⟩

theorem pair_cell (a b : List (List CP)) {i j k l m : ℕ}
    (hi : i<a.length) (hj : j<b.length) (hk : k<a[i].length) (hl : l<b[j].length)
    (hm : b[j].length=m) :
    atI ((pairProduct a b)[i*b.length+j]?.getD []) (k*m+l) =
      Joint104.Literal.Fixed.mul ((a[i][k]?.getD cardDefault).2)
        ((b[j][l]?.getD cardDefault).2) := by
  rw [pair_row a b hi hj]
  unfold atI
  rw [flat_get a[i] (fun x => b[j].map fun y => Joint104.Literal.Fixed.mul x.2 y.2)
    m (by intro x hx; simp [hm]) hk (by omega),
    List.getElem?_map,List.getElem?_eq_getElem hl,Option.map_some,Option.getD_some,
    List.getElem?_eq_getElem hk,Option.getD_some]
  rfl

theorem pair_cell_mem (a b : List (List CP)) {i j k l m : ℕ}
    (hi : i<a.length) (hj : j<b.length) (hk : k<a[i].length) (hl : l<b[j].length)
    (hm : b[j].length=m) :
    atI ((pairProduct a b)[i*b.length+j]?.getD []) (k*m+l) ∈
      ((pairProduct a b)[i*b.length+j]?.getD []) := by
  rw [pair_cell a b hi hj hk hl hm,pair_row a b hi hj]
  rw [List.getElem?_eq_getElem hk,Option.getD_some,List.getElem?_eq_getElem hl,Option.getD_some]
  exact List.mem_flatMap.mpr ⟨a[i][k],List.getElem_mem hk,List.mem_map.mpr ⟨b[j][l],List.getElem_mem hl,rfl⟩⟩

def xRows (r : Joint104.Literal.Local.Input) (n : ℕ) :=
  (nodes n).map fun u => Joint104.Control.cardinalAt (nodes 13) (oldXNormalized r u)
def yRows (r : Joint104.Literal.Local.Input) (n : ℕ) :=
  (nodes n).map fun u => Joint104.Control.cardinalAt (nodes 19) (oldYNormalized r u)

theorem interpolation_eq (r : Joint104.Literal.Local.Input) (n m : ℕ) :
    Joint104.Control.interpolation r (nodes n) (nodes m) (nodes 13) (nodes 19) =
      ((xRows r n).all (fun row => row.all Prod.fst) && (yRows r m).all (fun row => row.all Prod.fst),
        pairProduct (xRows r n) (yRows r m)) := rfl

theorem xRows_len (r : Joint104.Literal.Local.Input) (n : ℕ) :
    (xRows r n).length=n := by simp [xRows,nodes]
theorem yRows_len (r : Joint104.Literal.Local.Input) (n : ℕ) :
    (yRows r n).length=n := by simp [yRows,nodes]

theorem xRows_at (r : Joint104.Literal.Local.Input) {n : ℕ} (i : Fin n) :
    ((xRows r n)[i.val]?.getD []) =
      Joint104.Control.cardinalAt (nodes 13) (oldXNormalized r (node n i.val)) := by
  unfold xRows nodes
  have h : i.val < (List.range n).length := by simp
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.map_some,
    Option.getD_some,List.getElem_range]
theorem yRows_at (r : Joint104.Literal.Local.Input) {n : ℕ} (i : Fin n) :
    ((yRows r n)[i.val]?.getD []) =
      Joint104.Control.cardinalAt (nodes 19) (oldYNormalized r (node n i.val)) := by
  unfold yRows nodes
  have h : i.val < (List.range n).length := by simp
  rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.map_some,
    Option.getD_some,List.getElem_range]

theorem cardinalAt_len (xs : List OldI) (u : OldI) :
    (Joint104.Control.cardinalAt xs u).length=xs.length := by simp [Joint104.Control.cardinalAt]

#print axioms pair_cell
#print axioms pair_cell_mem
#print axioms interpolation_eq
#print axioms xRows_at
#print axioms yRows_at
/-- Actual old PositiveSource global interpolation operand at local row
    i,j and global column gx,gy, with the exact stored shared width and cap.
    Its physical target is explicit old clipped local node, not a new node. -/
theorem old_interp_operand {r : Joint104.Literal.Local.Input} {row : Joint104.Bernstein.Row}
    {b : Joint104.Literal.Box} {d : Joint104.Control.Data}
    (hs : Joint104.Control.Source r row b d)
    (i : Fin b.nx) (j : Fin b.nb) (gx : Fin 13) (gy : Fin 19) :
    let z := (((d.weights[i.val*b.nb+j.val]?.getD []).map Joint104.Literal.Fixed.I.lo)[gx.val*19+gy.val]?).getD 0
    CertDot.Holds ⟨z,Joint104.Literal.Cardinal.width d.weights⟩
      (globalX.cardinal (localXReal r (normalized i)) gx *
       globalBeta.cardinal (localYReal r (normalized j)) gy) ∧
      |z| ≤ (Joint104.Literal.Cardinal.magnitude d.weights : ℤ) := by
  obtain ⟨ps,hps,hp,hh,hmap,hMap,hW,hGuard,hDomain⟩ := source_fields hs
  let ax := xRows r b.nx
  let ay := yRows r b.nb
  have hweights : d.weights = pairProduct ax ay := by
    rw [hW,interpolation_eq]
  have hguard : ax.all (fun row => row.all Prod.fst) = true ∧ ay.all (fun row => row.all Prod.fst) = true := by
    rw [interpolation_eq] at hGuard
    simpa only [Bool.and_eq_true] using hGuard
  have hi : i.val < ax.length := by unfold ax; rw [xRows_len]; exact i.isLt
  have hj : j.val < ay.length := by unfold ay; rw [yRows_len]; exact j.isLt
  have eAx : ax[i.val] = Joint104.Control.cardinalAt (nodes 13) (oldXNormalized r (node b.nx i.val)) := by
    have h := xRows_at r i
    rw [← show ax=xRows r b.nx from rfl,List.getElem?_eq_getElem hi,Option.getD_some] at h
    exact h
  have eBy : ay[j.val] = Joint104.Control.cardinalAt (nodes 19) (oldYNormalized r (node b.nb j.val)) := by
    have h := yRows_at r j
    rw [← show ay=yRows r b.nb from rfl,List.getElem?_eq_getElem hj,Option.getD_some] at h
    exact h
  have hAx : ax[i.val].length = 13 := by rw [eAx,cardinalAt_len]; simp [nodes]
  have hBy : ay[j.val].length = 19 := by rw [eBy,cardinalAt_len]; simp [nodes]
  have hx : gx.val < ax[i.val].length := by rw [hAx]; exact gx.isLt
  have hy : gy.val < ay[j.val].length := by rw [hBy]; exact gy.isLt
  have hxs := List.all_eq_true.mp hguard.1 _ (List.getElem_mem hi)
  have hys := List.all_eq_true.mp hguard.2 _ (List.getElem_mem hj)
  have hxok : ((Joint104.Control.cardinalAt (nodes 13) (oldXNormalized r (node b.nx i.val)))[gx.val]?.getD
      cardDefault).1 = true := by
    rw [←eAx,List.getElem?_eq_getElem hx,Option.getD_some]
    exact List.all_eq_true.mp hxs _ (List.getElem_mem hx)
  have hyok : ((Joint104.Control.cardinalAt (nodes 19) (oldYNormalized r (node b.nb j.val)))[gy.val]?.getD
      cardDefault).1 = true := by
    rw [←eBy,List.getElem?_eq_getElem hy,Option.getD_some]
    exact List.all_eq_true.mp hys _ (List.getElem_mem hy)
  have hxmem := old_x_card r (old_node_mem i) gx hxok
  have hymem := old_y_card r (old_node_mem j) gy hyok
  have hByLen : ay.length=b.nb := yRows_len r b.nb
  have eflat : i.val*b.nb+j.val = i.val*ay.length+j.val := congrArg (fun q => i.val*q+j.val) hByLen.symm
  let rr := d.weights[i.val*b.nb+j.val]?.getD []
  let v := atI rr (gx.val*19+gy.val)
  have hr : rr ∈ d.weights := by
    unfold rr
    rw [hweights,eflat]
    exact pair_row_mem ax ay hi hj
  have hv : v ∈ rr := by
    unfold v rr
    rw [hweights,eflat]
    exact pair_cell_mem ax ay hi hj hx hy hBy
  have hm : inside (toI v)
      (globalX.cardinal (localXReal r (normalized i)) gx *
       globalBeta.cardinal (localYReal r (normalized j)) gy) := by
    unfold v rr
    rw [hweights,eflat,pair_cell ax ay hi hj hx hy hBy,eAx,eBy,mul_eq]
    exact mul_mem hxmem hymem
  have hc := old_cell (xs:=d.weights) (row:=rr) (a:=v) hr hv hm
  have hlen : rr.length=13*19 := by
    unfold rr
    rw [hweights,eflat,pair_row ax ay hi hj,flat_len _ _ 19 (by intro x hx; simp [hBy]),hAx]
  have hv' : gx.val*19+gy.val < rr.length := by rw [hlen]; exact flat_bound gx.isLt gy.isLt
  have he : ((rr.map Joint104.Literal.Fixed.I.lo)[gx.val*19+gy.val]?).getD 0 = v.lo := by
    unfold v atI
    rw [List.getElem?_map,List.getElem?_eq_getElem hv',Option.map_some,Option.getD_some]
    rfl
  dsimp only
  change CertDot.Holds ⟨((rr.map Joint104.Literal.Fixed.I.lo)[gx.val*19+gy.val]?).getD 0,
    Joint104.Literal.Cardinal.width d.weights⟩ _ ∧
    |((rr.map Joint104.Literal.Fixed.I.lo)[gx.val*19+gy.val]?).getD 0| ≤ _
  rw [he]
  refine ⟨hc.1,?_⟩
  rw [←Int.natCast_natAbs]
  exact Int.ofNat_le.mpr hc.2

#print axioms old_interp_operand
end Old104Adapter