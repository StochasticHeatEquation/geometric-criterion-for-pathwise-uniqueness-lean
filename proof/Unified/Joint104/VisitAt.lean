import Unified.Joint104.Throughout
import Unified.Joint104.Residual

namespace Joint104.Dual
open Theory01 Theory01.Usage

def Safe (a : Active) := ∀ g r, a = some (g,r) → Strict r

theorem preserve {idx} {d : Data} {v code active rest next} (ok : Safe active)
    (h : advance idx d.box d.base v code active = some (rest,next))
    (test : Obligation d v code active rest next) : Safe next := by
  intro g r e
  by_cases ht : v.event.tag = 8
  · obtain ⟨_,_,_,_,eq,_⟩ := test.2 ht
    exact ok _ _ (eq.symm.trans e)
  by_cases hr : v.event.tag = 7
  · obtain ⟨_,_,_,eq,hneg⟩ := test.1 hr
    rw [eq] at e
    cases e
    exact hneg
  subst next
  simp only [advance,ite_eq_right ht] at h
  split at h
  · simp at h
  · cases code with
    | nil => contradiction
    | cons a as =>
      cases a <;> simp [hr] at h

def before (idx : Index) (d : Data) : List Visit → List Instr → Active →
    Option (List Instr × Active)
  | [], code, a => some (code,a)
  | v::vs, code, a => do
    let (tail,b) ← advance idx d.box d.base v code a
    before idx d vs tail b

theorem locate {idx d code a vs} (h : VerifiedTrace idx d code a vs)
    (safe : Safe a) {i : Nat} {v} (hv : vs[i]? = some v) :
    ∃ program state rest next,
      before idx d (vs.take i) code a = some (program,state) ∧ Safe state ∧
      advance idx d.box d.base v program state = some (rest,next) ∧
      Obligation d v program state rest next := by
  induction h generalizing i with
  | done => simp at hv
  | @step code a w ws rest next step ob _ ih =>
    cases i with
    | zero =>
      simp at hv
      subst w
      exact ⟨code,a,rest,next,rfl,safe,step,ob⟩
    | succ i =>
      obtain ⟨p,s,t,b,reach,ok,act,test⟩ :=
        ih (preserve safe step ob) (i := i) (by simpa using hv)
      exact ⟨p,s,t,b,by simp [before,step,reach],ok,act,test⟩

theorem atDual {d : Data} (hd : d ∈ payload.data) {i : Nat} {v}
    (hv : (visits d)[i]? = some v) (tag : v.event.tag = 8) :
    ∃ program drop r m,
      before (base d.box) d ((visits d).take i) (script (leaves d.box)) none =
        some (program,some (drop,r)) ∧ Strict r ∧
      payload.bands[v.event.arg]? = some m ∧ m.Valid ∧
      Literal.Affine (bandInterval v.event.arg m) (Difference d m drop r v.event.pairs) ∧
      Throughout m (Difference d m drop r v.event.pairs) := by
  obtain ⟨program,state,rest,next,reach,ok,_,test⟩ :=
    locate (allVerified d hd).2 (by simp [Safe]) hv
  obtain ⟨drop,r,m,eq,h⟩ := dualInterval test tag
  exact ⟨program,drop,r,m,by rw [reach,eq],ok drop r eq,h⟩

#print axioms atDual
end Joint104.Dual
