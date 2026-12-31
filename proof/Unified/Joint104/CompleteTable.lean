import Unified.Joint104.AllH
import Unified.Joint104.OriginAt
import Unified.Joint104.RightFactors

namespace Joint104.Product
open Literal Literal.Block Literal.Upstream
set_option maxRecDepth 64000
set_option maxHeartbeats 110000000

theorem rightScale (i : Nat) (p : Panel) (hp : panels[i]? = some p) :
    (p.f : Int) = rowWidth ∧ (p.n : Int) = rowMagnitude := by
  have t : panels.all (fun q => decide ((q.f : Int) = rowWidth ∧ (q.n : Int) = rowMagnitude))
      = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp t _ (List.mem_of_getElem? hp))

/-- The two factors are addressed from the same inner product used for
the signed offset and the strict error bound. -/
theorem tableAt (i : Fin 55) (v : Fin 22) (x : Fin 13) (b : Fin 19) (k : Fin 20) :
    ∃ p g ys s, panels[i.val]? = some p ∧ Raw.edits[i.val]? = some g ∧
      g.Valid ∧ g.panel = i.val+1 ∧ Table.panels[i.val]? = some ys ∧
      p.slices[v.val*20+k.val]? = some s ∧ s.ws.length = 507 ∧
      (∀ l < 507, HFactor i v k l p s ∧
        ∃ a, ∃ w : Fixed.I, cols[l]? = some a ∧
          (digit a (x.val*19+b.val) : Int)-Fixed.S = w.lo ∧
          permitted w p.f p.n ∧ RightOrigin l (x.val*19+b.val) w) ∧
      let z := (terms (x.val*19+b.val) cols s.ws).sum
      let t := Table.atIndex ys (Table.index v x b k)
      t.natAbs < 2^52 ∧ t = Raw.table g v k x b z ∧
      (z-t*2^398).natAbs + (radius p.e p.m p.f p.n : Int) < (2^398 : Int) := by
  obtain ⟨p,hp,g,ys,s,hg,ok,tag,hy,hs,len,_,bound⟩ := everyValue i v x b k
  refine ⟨p,g,ys,s,hp,hg,ok,tag,hy,hs,len,?_,bound⟩
  intro l hl
  refine ⟨hFactor k.isLt hs (origins _ p hp v l v.isLt hl),?_⟩
  have t := rightScale _ _ hp
  rw [t.1,t.2]
  exact rightFactor l _ hl (by omega)

#print axioms tableAt
end Joint104.Product
