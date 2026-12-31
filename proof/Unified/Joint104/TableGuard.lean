import Unified.Joint104.TableInputs
import Unified.Joint104.CompleteTable

namespace Joint104.Product
open Literal Literal.Fixed Literal.Upstream Literal.Block
set_option maxRecDepth 65536
set_option maxHeartbeats 90000000

theorem panelError (i : Fin 55) {p} (hp : panels[i.val]? = some p) :
    exactError i.val ≤ radius p.e p.m p.f p.n := by
  apply errorLe (p := p)
  · intro v hv k hk l hl
    obtain ⟨q,loc,_,_,s,_,_,_,_,hs,_⟩ := everyValue i ⟨v,hv⟩ 0 0 ⟨k,hk⟩
    have same := Option.some.inj (loc.symm.trans hp)
    subst q
    exact (hIntervalAt (hFactor hk hs (origins i.val p hp v l hv hl))).1
  · intro l hl j hj
    obtain ⟨a,w,_,_,u,b⟩ := rightFactor l j hl hj
    obtain ⟨f,n⟩ := rightScale _ p hp
    rw [f,n,←wIntervalAt b]
    exact u

def TestAt (i : Fin 55) (v : Fin 22) (x : Fin 13) (b : Fin 19) (k : Fin 20) :=
  ∃ g ys, Raw.edits[i.val]? = some g ∧ g.Valid ∧ g.panel = i.val+1 ∧
    Table.panels[i.val]? = some ys ∧
    let z := (centerTerms i.val v.val k.val (x.val*19+b.val)).sum
    let t := Table.atIndex ys (Table.index v x b k)
    t.natAbs < 2^52 ∧ t = Raw.table g v k x b z ∧
    (z-t*2^398).natAbs + (exactError i.val : Int) < (2^398 : Int)

theorem strictTable (i : Fin 55) (v : Fin 22) (x : Fin 13) (b : Fin 19) (k : Fin 20) :
    TestAt i v x b k := by
  obtain ⟨p,g,ys,s,hp,hg,valid,tag,hy,_,len,origin,small,eq,lt⟩ := tableAt i v x b k
  have same : terms (x.val*19+b.val) cols s.ws =
      centerTerms i.val v.val k.val (x.val*19+b.val) := by
    apply sameTerms len
    intro l hl
    obtain ⟨h,a,w,ha,wa,_,we⟩ := origin l hl
    obtain ⟨u,hu,hz⟩ := (hIntervalAt h).2
    rw [wIntervalAt we] at wa
    exact ⟨u,a,hu,ha,hz,wa⟩
  rw [same] at eq lt
  refine ⟨g,ys,hg,valid,tag,hy,small,eq,?_⟩
  exact Int.lt_of_le_of_lt (Int.add_le_add_left (Int.ofNat_le.mpr (panelError i hp)) _) lt

#print axioms strictTable
end Joint104.Product
