import Unified.Joint104.Support

namespace Joint104.Base
open Theory01 Theory01.Usage Theory01.Framing Theory01.Panel49
open Literal.Selection

/-- The unrounded lower endpoints are computed before choosing their common scale. -/
def EndValues (s : Literal.Selection.Spec) (f : Nat → Int) : Prop :=
  if s.family = -1 then plain s = some f else
  ∃ l u x y g r cs p,
    Angular.edges[s.box]? = some (some (l,u)) ∧
    Angular.AtKey (l,s.family.toNat) x ∧ Angular.AtKey (u,s.family.toNat) y ∧
    Angular.family s.family.toNat = some g ∧ Angular.Allowed x g ∧ Angular.Allowed y g ∧
    Shift.evaluate l u g (Shift.bound x) (Shift.bound y) r = some cs ∧
    cs[s.choice]? = some p ∧
    f = fun j => (Shift.column g (Shift.bound x) (Shift.bound y) p j).lo

def FloorRow (c : ChoiceWords) (v : Row) : Prop :=
  ∃ e : Nat, (e : Int) = 42 - c.2.2.2.2.1 ∧ (0 : Int) < 2^e ∧
    ∃ f, EndValues (spec c) f ∧ ∀ i : Fin 19,
      v[i] * 2^224 ≤ f i.val * 2^e ∧ f i.val * 2^e < (v[i]+1)*2^224

theorem commonFloor {i c v z} (h : Support i c v z) : FloorRow c v := by
  refine ⟨z.exponent,h.scales.2.2.1,h.scales.2.2.2.1,?_⟩
  suffices ∃ f, EndValues (spec c) f ∧ FitsLower z f by
    obtain ⟨f,hf,fit⟩ := this
    refine ⟨f,hf,fun j => ?_⟩
    rw [(h.scales.2.2.2.2 j).1]
    exact fit j
  have recalc := h.lower
  unfold Recomputed at recalc
  split at recalc
  · rename_i neg
    obtain ⟨f,e,fit⟩ := recalc
    refine ⟨f,?_,fit⟩
    unfold EndValues
    rw [ite_eq_left (show (spec c).family = -1 from neg)]
    exact e
  · rename_i pos
    obtain ⟨l,u,x,y,g,r,cs,p,edge,hx,hy,hg,ax,ay,ok,hp,eq⟩ := recalc
    refine ⟨fun j => (Shift.column g (Shift.bound x) (Shift.bound y) p j).lo,?_,
      aligned h.scales eq⟩
    unfold EndValues
    rw [ite_eq_right (show (spec c).family ≠ -1 from pos)]
    exact ⟨l,u,x,y,g,r,cs,p,edge,hx,hy,hg,ax,ay,ok,hp,rfl⟩

theorem exactBase (i : Nat) (hi : i < 12548) :
    ∃ c s v, RecordAt specs rows i c s v ∧
      Block5.lookup Block5.paragraph i = some (six c,v) ∧
      table (c.1,c.2.1) = v ∧ FloorRow c v ∧ Angular.Endpoints c ∧
      ∃ d ∈ payload.data, d.box = c.1 ∧ Used d c.2.1 := by
  obtain ⟨c,s,v,z,h,src,e,ok,u⟩ := everyRow i hi
  exact ⟨c,s,v,h,src,e,commonFloor ok,ok.endpoints,u⟩

#print axioms exactBase
end Joint104.Base
