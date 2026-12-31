import Unified.Joint104.TableProof
import Unified.Joint104.ShiftCheck

namespace Joint104.Product
open Literal Literal.Block Literal.Upstream Literal.Fixed

def HFactor (i v k l : Nat) (p : Panel) (s : Slice) :=
  ∃ x t w z,
    (Cardinal.nodes 22)[v]? = some x ∧ times507[l]? = some t ∧ s.ws[l]? = some w ∧
    let a := amplitudeNode i x
    let h := Trans.expGrid t
    let d := (shiftTerms a h).1
    0 < a.lo ∧ a.lo ≤ a.hi ∧ a.hi < S ∧ 0 < h.lo ∧ h.lo ≤ h.hi ∧ 0 < d.lo ∧ d.lo ≤ d.hi ∧
    (shiftTerms a h).2[k]? = some z ∧ (w:Int) = z.lo ∧ 0 ≤ z.lo ∧ z.lo ≤ z.hi ∧
    z.hi-z.lo ≤ (p.e:Int) ∧ z.hi ≤ (p.m:Int)

theorem hFactor {i v k l p s} (hk : k < 20) (hs : (p : Panel).slices[v*20+k]? = some s)
    (computed : ShiftAt i v p.e p.m ((p.slices.drop (v*20)).take 20) l) :
    HFactor i v k l p s := by
  obtain ⟨x,t,hx,ht,bounds⟩ := computed
  obtain ⟨s',w,z,h',hw,hz,rest⟩ := shiftEntries bounds hk
  rw [List.getElem?_take_of_lt hk,List.getElem?_drop,hs] at h'
  cases h'
  obtain ⟨a,b,c,d,e,f,g,_⟩ := bounds
  exact ⟨x,t,w,z,hx,ht,hw,a,b,c,d,e,f,g,hz,rest⟩

#print axioms hFactor
end Joint104.Product
