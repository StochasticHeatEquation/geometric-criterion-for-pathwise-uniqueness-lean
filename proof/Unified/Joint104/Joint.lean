import Unified.Joint104.Paths
import Unified.Joint104.Dictionary
import Unified.Joint104.Requests

namespace Joint104
open Theory01 Theory01.Framing Theory01.Usage

namespace Angular
open Theory01.Panel49 (ChoiceWords angleKeys)

structure AtKey (k : Usage.Pair) (x : Entry) : Prop where
  present : x ∈ entries
  key : x.key = k
  valid : Valid x

theorem resolve {k} (hk : k ∈ angleKeys) : ∃ x, AtKey k x := by
  rw [← projection] at hk
  obtain ⟨x,h,e⟩ := List.mem_map.mp hk
  exact ⟨x,h,e,valid h⟩

theorem single {k x y} (a : AtKey k x) (b : AtKey k y) : x = y := by
  obtain ⟨i,hi⟩ := List.getElem?_of_mem a.present
  obtain ⟨j,hj⟩ := List.getElem?_of_mem b.present
  have eq : i = j := onePosition (k := k)
    (by rw [List.getElem?_map,hi]; exact congrArg some a.key)
    (by rw [List.getElem?_map,hj]; exact congrArg some b.key)
  subst j
  exact Option.some.inj (hi.symm.trans hj)

/-- The two lookups use one family and both scalar bounds, each with
its own epsilon allowance. Only unshifted rows omit the request. -/
def Endpoints (c : ChoiceWords) : Prop :=
  ∃ l u : Nat, edges[c.1]? = some (some (l,u)) ∧ l < u ∧ u ≤ 500 ∧
    (c.2.2.1 = -1 ∨ (0 ≤ c.2.2.1 ∧ ∃ x y g,
      AtKey (l,c.2.2.1.toNat) x ∧ AtKey (u,c.2.2.1.toNat) y ∧
      family c.2.2.1.toNat = some g ∧ Allowed x g ∧ Allowed y g))

theorem both {c} (hc : c ∈ specs) : Endpoints c := by
  obtain ⟨l,u,e,lt,le,q⟩ := demands hc
  refine ⟨l,u,e,lt,le,?_⟩
  rcases q with neg | ⟨pos,lo,hi⟩
  · exact .inl neg
  obtain ⟨x,hx⟩ := resolve lo
  obtain ⟨y,hy⟩ := resolve hi
  obtain ⟨g,hg,ok⟩ := hx.valid.1
  obtain ⟨f,hf,good⟩ := hy.valid.1
  have ex : x.out.family = c.2.2.1.toNat := congrArg Prod.snd hx.key
  have ey : y.out.family = c.2.2.1.toNat := congrArg Prod.snd hy.key
  rw [ex] at hg
  rw [ey] at hf
  have eq := Option.some.inj (hg.symm.trans hf)
  subst f
  exact .inr ⟨pos,x,y,g,hx,hy,hg,ok,good⟩

theorem no_unused {x} (hx : x ∈ entries) :
    ∃ c ∈ specs, x.key ∈ requested c := by
  apply (used_iff x.key).mp
  rw [← projection]
  exact List.mem_map.mpr ⟨x,hx,rfl⟩

end Angular

/-- All three sets of addresses refer to the same decoded data.
The support comparison and the angular operand evaluation are separate. -/
theorem sourceRows (i : Nat) (hi : i < 12548) :
    ∃ x s r, RecordAt specs rows i x s r ∧
      Block5.lookup Block5.paragraph i = some (six x,r) ∧
      table (x.1,x.2.1) = r ∧ Angular.Endpoints x ∧
      ∃ d ∈ payload.data, d.box = x.1 ∧ Used d x.2.1 := by
  obtain ⟨x,s,r,rec',src,v,used⟩ := everyChoice i hi
  exact ⟨x,s,r,rec',src,v,Angular.both (List.mem_of_getElem? rec'.choice),used⟩

theorem eventRows {d} (hd : d ∈ payload.data) {es} (he : es ∈ d.panels)
    {a} (ha : a ∈ es) {w} (hw : w ∈ a.pairs) :
    Runs (payload.bands.map projectEnds) [.parameter] es ∧
    a.tag = 8 ∧ 0 < w.2 ∧ ∃ m v, payload.bands[a.arg]? = some m ∧
    m.Valid ∧ combined d m w.1 = some v ∧
    ((w.1 < d.base ∧ ∃ i x s, Hit (d.box,w.1) i x s v ∧ Angular.Endpoints x) ∨
      (d.base ≤ w.1 ∧ (d.box,w.1) ∉ keys ∧ m.rows[w.1-d.base]? = some v ∧
        Scaled m (w.1-d.base) v)) := by
  obtain ⟨tag,pos,m,v,loc,ok,e,q⟩ := reference hd he ha hw
  refine ⟨traversal _ hd _ he,tag,pos,m,v,loc,ok,e,?_⟩
  rcases q with ⟨lt,i,x,s,h⟩ | other
  · exact .inl ⟨lt,i,x,s,h,Angular.both (List.mem_of_getElem? h.record.choice)⟩
  · exact .inr other

#print axioms Angular.single
#print axioms Angular.no_unused
#print axioms sourceRows
#print axioms eventRows
end Joint104
