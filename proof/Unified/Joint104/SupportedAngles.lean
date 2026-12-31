import Unified.Joint104.CompleteAngles
import Unified.Joint104.DualReplay

namespace Joint104.Base
open Theory01 Theory01.Usage Theory01.Framing Theory01.Panel49
open Literal.Selection

def OperandAt (k : Theory01.Usage.Pair) (x : Angular.Entry) :=
  Angular.AtKey k x ∧
    ∃ i : Nat, ∃ raw e, Raw.inputs[i]? = some raw ∧ Angular.entries[i]? = some x ∧
      Literal.Angular.bounds[i]? = some e ∧ Raw.relate raw x ∧
      Literal.AngularCompletion.Evaluated x e

def Computed (s : Literal.Selection.Spec) (f : Nat → Int) : Prop :=
  if s.family = -1 then plain s = some f else
  ∃ l u x y g r cs p,
    Angular.edges[s.box]? = some (some (l,u)) ∧
    OperandAt (l,s.family.toNat) x ∧ OperandAt (u,s.family.toNat) y ∧
    Angular.family s.family.toNat = some g ∧ Angular.Allowed x g ∧ Angular.Allowed y g ∧
    Shift.evaluate l u g (Shift.bound x) (Shift.bound y) r = some cs ∧
    cs[s.choice]? = some p ∧
    f = fun j => (Shift.column g (Shift.bound x) (Shift.bound y) p j).lo

def Verified (c : ChoiceWords) (v : Row) :=
  Angular.Endpoints c ∧
  ∃ e : Nat, (e : Int) = 42 - c.2.2.2.2.1 ∧ (0 : Int) < 2^e ∧
    ∃ f, Computed (spec c) f ∧ ∀ i : Fin 19,
      v[i] * 2^224 ≤ f i.val * 2^e ∧ f i.val * 2^e < (v[i]+1)*2^224

theorem verified {c v} (h : FloorRow c v) (ends : Angular.Endpoints c) : Verified c v := by
  obtain ⟨e,he,pos,f,hf,round⟩ := h
  refine ⟨ends,e,he,pos,f,?_,round⟩
  unfold EndValues at hf
  unfold Computed
  split
  · rename_i eq
    rw [ite_eq_left eq] at hf
    exact hf
  · rename_i hne
    rw [ite_eq_right hne] at hf
    obtain ⟨l,u,x,y,g,r,cs,p,loc,hx,hy,t⟩ := hf
    exact ⟨l,u,x,y,g,r,cs,p,loc,⟨hx,Angular.byKey hx⟩,⟨hy,Angular.byKey hy⟩,t⟩

theorem everyVerified (i : Nat) (hi : i < 12548) :
    ∃ c s v, RecordAt specs rows i c s v ∧
      Block5.lookup Block5.paragraph i = some (six c,v) ∧
      table (c.1,c.2.1) = v ∧ Verified c v ∧
      ∃ d ∈ payload.data, d.box = c.1 ∧ Used d c.2.1 := by
  obtain ⟨c,s,v,rec',source,h,t,ends,u⟩ := exactBase i hi
  exact ⟨c,s,v,rec',source,h,verified t ends,u⟩

#print axioms everyVerified
end Joint104.Base

namespace Joint104.Dual
open Theory01 Theory01.Usage Theory01.Framing

def VerifiedWeight (d : Data) (m : Band) (w : Pair) :=
  0 < w.2 ∧ ∃ v, combined d m w.1 = some v ∧
    ((w.1 < d.base ∧ ∃ i x s, Hit (d.box,w.1) i x s v ∧ Base.Verified x v) ∨
      (d.base ≤ w.1 ∧ (d.box,w.1) ∉ keys ∧ m.rows[w.1-d.base]? = some v ∧
        Scaled m (w.1-d.base) v))

theorem byWeight {d m w} (h : Resolved d m w) : VerifiedWeight d m w := by
  obtain ⟨pos,v,get,a⟩ := h
  refine ⟨pos,v,get,?_⟩
  rcases a with ⟨lt,i,x,s,z,hit,_,floor,ends⟩ | t
  · exact .inl ⟨lt,i,x,s,hit,Base.verified floor ends⟩
  · exact .inr t

#print axioms byWeight
end Joint104.Dual
