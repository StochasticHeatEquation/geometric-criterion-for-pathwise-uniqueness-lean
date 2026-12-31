import Unified.Joint104.Rule
import Unified.Joint104.Catalogue
import Unified.Joint104.Cardinal

-- Upstream/Nodes
namespace Joint104.Literal.Upstream
open Fixed
set_option maxHeartbeats 10000000
set_option maxRecDepth 65536

def times (i : Nat) := (mapped i).map Prod.fst
def residual := (meshPoints.drop 1710).map Prod.fst
def times507 := Cardinal.nodes 32 ++ residual

theorem last25 : residual = ((List.range 25).map (90 + ·)).flatMap times := by
  have e : List.range 115 = List.range 90 ++ (List.range 25).map (90+·) := by decide +kernel
  have h : ((List.range 90).flatMap mapped).length = 1710 := by decide +kernel
  rw [residual,meshPoints,e,List.flatMap_append,←h,List.drop_left,List.map_flatMap]
  rfl

def validTime (x : I) :=
  decide (0 < x.lo ∧ x.lo ≤ x.hi ∧ Trans.halvings x.lo ≤ 20 ∧ Trans.halvings x.hi ≤ 20)

def exponentCheck (xs es : List I) :=
  xs.all validTime && decide (xs.map Trans.expGrid = es)

theorem exponentValues {xs es} (b : exponentCheck xs es = true) :
    (∀ x ∈ xs, 0 < x.lo ∧ x.lo ≤ x.hi ∧ Trans.halvings x.lo ≤ 20 ∧ Trans.halvings x.hi ≤ 20) ∧
    xs.map Trans.expGrid = es := by
  simpa only [exponentCheck,validTime,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using b

theorem appendExp {xs ys es fs}
    (a : exponentCheck xs es = true) (b : exponentCheck ys fs = true) :
    exponentCheck (xs ++ ys) (es ++ fs) = true := by
  have p := (exponentValues a).2
  have q := (exponentValues b).2
  rw [exponentCheck,List.all_append,List.map_append,p,q,
      (Bool.and_eq_true_iff.mp a).1,(Bool.and_eq_true_iff.mp b).1]
  simp

theorem wholeExp {x e ns es} (a : Cardinal.Grid x 32)
    (b : exponentCheck x e = true)
    (order : (List.range 25).map (90 + ·) = ns)
    (c : exponentCheck (ns.flatMap times) es = true) :
    exponentCheck times507 (e ++ es) = true := by
  rw [times507,last25,order,←a.1]
  exact appendExp b c

#print axioms wholeExp
end Joint104.Literal.Upstream
