import Unified.Joint104.Applied
import Unified.Joint104.CommonFloor
import Unified.Joint104.Grouped

namespace Joint104.Dual
open Theory01 Theory01.Usage Theory01.Framing

/-- Accumulate multiplicities before reading each coefficient, including repeated indices. -/
noncomputable def residual (d : Data) (m : Band) (drop : Bool) (r : Nat)
    (ps : List Pair) (i : Nat) : Int :=
  2^43 * Literal.expand drop r i -
    if h : i < 19 then totalByIndex (coefficient d m ⟨i,h⟩) ps (d.base + m.rows.length) else 0

def Resolved (d : Data) (m : Band) (w : Pair) :=
  0 < w.2 ∧ ∃ row, combined d m w.1 = some row ∧
    ((w.1 < d.base ∧ ∃ k c s z, Hit (d.box,w.1) k c s row ∧
       Base.Support k c row z ∧ Base.FloorRow c row ∧ Angular.Endpoints c) ∨
     (d.base ≤ w.1 ∧ (d.box,w.1) ∉ keys ∧ m.rows[w.1-d.base]? = some row ∧
       Scaled m (w.1-d.base) row))

theorem resolve {d m w} (h : SupportedPair d m w) : Resolved d m w := by
  obtain ⟨hpos,row,hrow,other⟩ := h
  refine ⟨hpos,row,hrow,?_⟩
  rcases other with ⟨lt,k,c,s,z,hit,ok⟩ | more
  · exact .inl ⟨lt,k,c,s,z,hit,ok,Base.commonFloor ok,ok.endpoints⟩
  · exact .inr more

theorem resolvedReplay {d : Data} (hd : d ∈ payload.data) {i : Nat} {v}
    (hv : (visits d)[i]? = some v) (tag : v.event.tag = 8) :
    ∃ program drop r m,
      before (base d.box) d ((visits d).take i) (script (leaves d.box)) none =
        some (program,some (drop,r)) ∧ Strict r ∧
      payload.bands[v.event.arg]? = some m ∧ m.Valid ∧
      (∀ w ∈ v.event.pairs, Resolved d m w) ∧
      Difference d m drop r v.event.pairs = residual d m drop r v.event.pairs ∧
      Literal.Affine (bandInterval v.event.arg m) (residual d m drop r v.event.pairs) ∧
      Throughout m (residual d m drop r v.event.pairs) := by
  obtain ⟨p,drop,r,m,start,neg,loc,ok,rows,interval⟩ := applied hd hv tag
  obtain ⟨es,he,ha⟩ := originalEvent (List.mem_of_getElem? hv)
  have eq : Difference d m drop r v.event.pairs = residual d m drop r v.event.pairs := by
    funext j
    by_cases hj : j < 19
    · simpa only [residual,dite_eq_left hj] using groupEvent hd he ha loc drop r ⟨j,hj⟩
    · simp only [Difference,residual,dite_eq_right hj]
  rw [eq] at interval
  exact ⟨p,drop,r,m,start,neg,loc,ok,fun w hw => resolve (rows w hw),eq,interval⟩

#print axioms resolvedReplay
end Joint104.Dual
