import Unified.Joint104.Kronecker
import Unified.Joint104.Bernstein

-- CoefficientScale
namespace Joint104.Literal.Width
open Fixed
def ratio (a b : Int) := divInt (point a) b
def atNode (a b k : Nat) (x : I) := Fixed.add (ratio a k) (mul (ratio ((b:Int)-a) k) x)
def delta (x y : I) := Fixed.add x (neg y)


def weighted (z b : I) (second : Bool) :=
  let d := mul (delta (point 2) b) z
  let k := divInt (delta (divide one z) one) 2
  let p := Fixed.add b d
  let alpha := Fixed.add one p
  let t := delta one b
  let a := if second then delta (mul (point 10) k) (ratio 13 2) else one
  let l := ratio 119 100
  let L := ratio 17 25
  let half := divInt one 2
  let inv2d := divide (neg t) (mul (point 2) d)
  let v := mul (mul L alpha) p
  let dd := mul (mul L d) d
  let row := [
    a,mul k d,half,half,
    mul L d,dd,mul (neg L) d,v,
    inv2d,inv2d,
    inv2d,inv2d,divInt (neg t) 2,
    divide (mul (mul (point (-2)) l) d) t,
    Fixed.add a (divide (mul (mul d l) l) t),mul k d,
    v,mul (mul (neg L) (Fixed.add alpha p)) d,dd,
    mul (mul (mul (point (-2)) L) alpha) p,mul (mul (mul (point 2) L) alpha) d,
    delta a (divide d (mul (point 2) t)),mul k d,
    mul (mul (neg L) p) d,dd,
    divInt (Fixed.add one (divide d t)) 2,
    mul (mul L alpha) d,
    half]
  (row.map (mul t)) ++ [point (-1),point (-1),point (-1)]

end Joint104.Literal.Width

-- Upstream/Matrix
namespace Joint104.Literal.Upstream
open Width Fixed
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- The outer key is the original certificate ID. Within each column
the two indices select a field and its nonzero coefficient, respectively. -/
def placement : List (Nat × List (Nat × Nat)) := [
  (0,[(0,0),(5,1),(1,2),(2,3)]),
  (1,[(9,4),(10,5),(11,6),(12,7)]),
  (3,[(1,8),(2,9)]),
  (4,[(1,10),(2,11),(6,12)]),
  (5,[(3,13)]),
  (6,[(3,14),(7,15)]),
  (7,[(12,16),(13,17),(14,18)]),
  (8,[(12,19),(13,20)]),
  (9,[(4,21),(8,22)]),
  (10,[(15,23),(16,24)]),
  (11,[(4,25)]),
  (12,[(15,26)]),
  (14,[(3,27)]),
  (19,[(0,28)]),
  (20,[(0,29),(4,30)])]

theorem layout :
    placement.map Prod.fst = [0,1,3,4,5,6,7,8,9,10,11,12,14,19,20] ∧
    (placement.flatMap Prod.snd).map Prod.snd = List.range 31 ∧
    ∀ z ∈ placement, (z.2.map Prod.fst).Nodup ∧ ∀ j ∈ z.2.map Prod.fst, j < 17 := by
  refine ⟨rfl,rfl,?_⟩
  have a : placement.all (fun z => decide ((z.2.map Prod.fst).Nodup) &&
      (z.2.map Prod.fst).all (fun j => decide (j<17))) = true := by decide +kernel
  simpa only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] using a

def expandWeights (w : List I) := placement.map fun u =>
  (List.range 17).map fun i =>
    match u.2.lookup i with
    | none => Fixed.point 0
    | some j => Cardinal.atI w j

theorem dimensions (w) :
    (expandWeights w).length = 15 ∧ ∀ col ∈ expandWeights w, col.length = 17 := by
  constructor
  · rw [expandWeights,List.length_map]; rfl
  intro col h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  rw [List.length_map,List.length_range]

/-- The source uses max(r.x / 1000000, 1/3). Keeping this endpoint as
an exact fraction matters for the five boxes starting at 333333. -/
def clippedX (r : Local.Input) (x : I) :=
  if r.x ≤ 333333 then atNode 1000000 (3*r.y) 3000000 x
  else atNode r.x r.y 1000000 x

def boxDomain (r : Local.Input) :=
  333333 ≤ r.x ∧ r.x < r.y ∧ r.y ≤ 408250 ∧
  (400000 ≤ r.x ∨ r.y ≤ 400000) ∧ r.lo < r.hi ∧ r.hi ≤ 500

instance (r) : Decidable (boxDomain r) := by unfold boxDomain;infer_instance

theorem clippedEndpoints {r : Local.Input} (g : boxDomain r) :
    ∃ a b d : Nat, 0 < d ∧ a < b ∧ 3*a ≥ d ∧
      1000000*a ≥ d*r.x ∧ (3*a = d ∨ 1000000*a = d*r.x) ∧
      1000000*b = d*r.y ∧ 4000*b ≤ 1633*d ∧
      ∀ x, clippedX r x = atNode a b d x := by
  unfold boxDomain at g
  by_cases h : r.x ≤ 333333
  · refine ⟨1000000,3*r.y,3000000,by decide,by omega,by decide,by omega,
      Or.inl rfl,by omega,by omega,?_⟩
    intro x;rw [clippedX,if_pos h]
  refine ⟨r.x,r.y,1000000,by decide,by omega,by omega,by omega,Or.inr rfl,rfl,by omega,?_⟩
  intro x;rw [clippedX,if_neg h]

def boxMatrix (r : Local.Input) (x y : I) :=
  let z := clippedX r x
  let b := atNode r.lo r.hi 1000 y
  let d := mul (delta (Fixed.point 2) b) z
  let t := delta one b
  let ok := decide (0 < z.lo ∧ 0 < t.lo ∧ 0 < d.lo ∧ z.lo ≤ z.hi ∧ t.lo ≤ t.hi ∧ d.lo ≤ d.hi)
  (ok,expandWeights (Width.weighted z b (decide (400000 ≤ r.x))))

def boxMatrices (r : Local.Input) (xs ys : List I) :=
  xs.flatMap fun x => ys.map fun y => boxMatrix r x y

end Joint104.Literal.Upstream
