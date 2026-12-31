import Unified.Joint104.JointDomains
import Unified.Joint104.IntervalAt
import Unified.Joint104.Decode22
import Unified.Joint104.TableGuard
import Unified.Joint104.SupportedAngles
import Unified.Joint104.AllControls

namespace Joint104
open Theory01 Theory01.Framing Theory01.Usage Theory01.Panel49
open Literal.Fixed Literal.Upstream
set_option maxRecDepth 65536
set_option maxHeartbeats 180000000

/-- Joint finite instantiation for the record decoded by Source. The table is
the one used by ControlPack.Input. For each box, the leaf list in OnRecord is
also the source of the row program in Dual.Stream. -/
structure Acceptance : Prop where
  decoded : Certified payload
  dimensions : payload.bands.length = 67 ∧ payload.data.length = 35 ∧
    ∀ d ∈ payload.data, d.panels.length = 56
  domains : Literal.JointDomains
  signs : starts.length = 9
  roots : proposed.map Prod.fst = starts ∧
    ∀ p ∈ proposed, bisect (mesh p.1) (mesh (p.1+1)) 217 = ((p.2:Int),(p.2:Int)+1) ∧
      eval19 p.2 * eval19 ((p.2:Int)+1) < 0
  quadrature : abscissas.length = 19 ∧ ∀ x ∈ abscissas, GoodWeight x (weight x)
  weights : rule = abscissas.map (fun x => (x,weight x))
  grid : meshPoints.length = 2185 ∧ (cell 0).1.lo = S/2^90 ∧
    ∀ i ∈ List.range 115, tiled i = true ∧ (mapped i).length = 19 ∧
      ∀ p ∈ mapped i, Literal.Fixed.Inside i p
  reduction : Sharp LeftSeen lagWidth lagMag ∧ Sharp RightSeen redWidth redMag
  parameters : ∀ l < 507, ∀ j < 247, RightOrigin l j (Product.wInterval l j)
  amplitudes : ∀ i < 55, ∀ v < 22, ∀ k < 20, ∀ l < 507, ∃ p s,
    Product.panels[i]? = some p ∧ p.slices[v*20+k]? = some s ∧ Product.HFactor i v k l p s
  strictTable : ∀ i v x b k, Product.TestAt i v x b k
  controls : ∀ i d, payload.data[i]? = some d → Control.OnRecord i d
  globalRadius : Literal.ControlPack.combineSizes ((List.range 55).map
    (fun i => Control.measure (Control.basisPanel i (Literal.Cardinal.nodes 22)))) = Literal.ControlPack.globalSize
  amplitudeDecode :
    (Literal.Cardinal.encoded (Literal.Cardinal.computed (Literal.Cardinal.nodes 22))).map
      (fun ws => ws.map (fun w : Nat => (w : Int) - 2^244)) =
        (Literal.Cardinal.rows (Literal.Cardinal.computed (Literal.Cardinal.nodes 22))).map
          (fun xs => xs.map Literal.Fixed.I.lo)
  auxiliary : Raw.positiveBlock = Literal.Catalogue.auxiliary.flatMap (fun xs => (xs.length,1)::xs) ∧
    Literal.Catalogue.auxiliary.map List.length = [11,11,16,60,18,18,9,19] ∧
    ∀ p ∈ Literal.Catalogue.auxiliary.flatten, 0 < p.1 ∧ 0 < p.2
  denominators : 0 < Literal.Catalogue.expOne.lo ∧ 0 < piGrid.lo ∧ 0 < normal.lo
  angularSizes : Raw.inputs.length = 2426 ∧ Angular.entries.length = 2426
  angles : ∀ i < 2426, ∃ raw x e, Raw.inputs[i]? = some raw ∧ Angular.entries[i]? = some x ∧
    Literal.Angular.bounds[i]? = some e ∧ Raw.relate raw x ∧ Literal.AngularCompletion.Evaluated x e
  requests : Angular.entries.map Angular.Entry.key = angleKeys ∧
    ∀ k, k ∈ angleKeys ↔ ∃ c ∈ specs, k ∈ Angular.requested c
  keyPosition : ∀ i j : Nat, ∀ k : Theory01.Usage.Pair, (Angular.entries.map Angular.Entry.key)[i]? = some k →
    (Angular.entries.map Angular.Entry.key)[j]? = some k → i = j
  keyUnique : ∀ k x y, Angular.AtKey k x → Angular.AtKey k y → x = y
  support : ∀ i < 12548, ∃ c s v, RecordAt specs rows i c s v ∧
    Block5.lookup Block5.paragraph i = some (six c,v) ∧ table (c.1,c.2.1) = v ∧
    Base.Verified c v ∧ ∃ d ∈ payload.data, d.box = c.1 ∧ Used d c.2.1
  matrices : ∀ k < 67, ∃ m, payload.bands[k]? = some m ∧ m.Valid ∧ m.rows.length = extra k
  streams : ∀ d ∈ payload.data, Dual.Stream d
  residuals : ∀ d ∈ payload.data, ∀ i v, (Dual.visits d)[i]? = some v → v.event.tag = 8 →
    ∃ program drop r m,
      Dual.before (Dual.base d.box) d ((Dual.visits d).take i) (Dual.script (Dual.leaves d.box)) none =
        some (program,some (drop,r)) ∧ Dual.Strict r ∧
      payload.bands[v.event.arg]? = some m ∧ m.Valid ∧
      (∀ w ∈ v.event.pairs, Dual.VerifiedWeight d m w) ∧
      Dual.Difference d m drop r v.event.pairs = Dual.residual d m drop r v.event.pairs ∧
      Literal.Affine (Dual.bandInterval v.event.arg m) (Dual.residual d m drop r v.event.pairs) ∧
      Dual.Throughout m (Dual.residual d m drop r v.event.pairs) ∧
      Dual.OverInterval m (Dual.residual d m drop r v.event.pairs)

theorem joint104 : Acceptance := by
  refine ⟨certified,locations certified,Literal.jointDomains,nine,quadrature_brackets,checkedRule,rule_exact,mesh_valid,
    ⟨leftSharp,rightSharp⟩,Product.parameters,?_,Product.strictTable,fun _ _ hd => Control.sameRecord hd,
    Literal.ControlPack.sharedSize,Literal.Cardinal.decode22,
    ⟨Raw.positiveRead,Literal.Catalogue.positive_lists⟩,Literal.Catalogue.denominators,
    ⟨Raw.exactCount,Angular.count⟩,Angular.byPosition,
    ⟨Angular.projection,Angular.used_iff⟩,fun _ _ _ => Angular.onePosition,fun _ _ _ => Angular.single,
    Base.everyVerified,matrixAt certified,Dual.streamValid,?_⟩
  · intro i hi v hv k hk l hl
    obtain ⟨p,hp,_,_,s,_,_,_,_,hs,_⟩ := Product.everyValue ⟨i,hi⟩ ⟨v,hv⟩ 0 0 ⟨k,hk⟩
    exact ⟨p,s,hp,hs,Product.hFactor hk hs (Product.origins i p hp v l hv hl)⟩
  · intro d hd i v hv tag
    obtain ⟨program,drop,r,m,reach,neg,get,ok,all,t⟩ := Dual.resolvedReplay hd hv tag
    exact ⟨program,drop,r,m,reach,neg,get,ok,fun w hw => Dual.byWeight (all w hw),
      t.1,t.2.1,t.2.2,Dual.overInterval ok t.2.1⟩

/-- Application to a dual event at a specified record position. Both the
reconstructed controls and the row replay use the very same leaf list. -/
theorem atDualVisit {k : Nat} {d : Theory01.Usage.Data}
    (hd : payload.data[k]? = some d) {i : Nat} {v}
    (hv : (Dual.visits d)[i]? = some v) (tag : v.event.tag = 8) :
    Control.OnRecord k d ∧
    ∃ program drop r m,
      Dual.before (Dual.base d.box) d ((Dual.visits d).take i) (Dual.script (Dual.leaves d.box)) none =
        some (program,some (drop,r)) ∧ Dual.Strict r ∧
      payload.bands[v.event.arg]? = some m ∧ m.Valid ∧
      (∀ w ∈ v.event.pairs, Dual.VerifiedWeight d m w) ∧
      Dual.Difference d m drop r v.event.pairs = Dual.residual d m drop r v.event.pairs ∧
      Literal.Affine (Dual.bandInterval v.event.arg m) (Dual.residual d m drop r v.event.pairs) ∧
      Dual.Throughout m (Dual.residual d m drop r v.event.pairs) ∧
      Dual.OverInterval m (Dual.residual d m drop r v.event.pairs) :=
  ⟨joint104.controls k d hd, joint104.residuals d (List.mem_of_getElem? hd) i v hv tag⟩

#print axioms atDualVisit
#print axioms joint104
end Joint104
