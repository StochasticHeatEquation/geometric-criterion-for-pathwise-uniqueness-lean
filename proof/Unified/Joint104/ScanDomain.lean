import Unified.Joint104.ScanGrid

namespace Joint104.Literal.AngularCompletion
open Fixed _root_.Joint104.Literal.Angular
open Joint104.Angular (Entry Family family)

def nodeArgument (k : Nat) (second : Bool) : I :=
  let t := (k : Int)*(S/128)
  if second then ⟨t-S/128,t+S/128⟩ else ⟨t,t⟩

def gaussian (x : I) := expI (divInt (neg (mul x x)) 2)
def maxZ : Int := 10001*S/10000
def Enclosed (z : I) := 0 ≤ z.lo ∧ z.lo ≤ z.hi ∧ z.hi ≤ maxZ
instance (z) : Decidable (Enclosed z) := by unfold Enclosed; infer_instance

def Known (i n : Nat) :=
  ∀ k, i ≤ k → k < i+n → ∀ second, Enclosed (gaussian (nodeArgument k second))

def checkGrid (i n : Nat) :=
  (List.range' i n).all fun k =>
    decide (Enclosed (gaussian (nodeArgument k false))) &&
    decide (Enclosed (gaussian (nodeArgument k true)))

theorem extract {i n} (h : checkGrid i n = true) : Known i n := by
  intro k lo hi second
  have e := List.all_eq_true.mp h k (List.mem_range'.mpr ⟨k-i,by omega,by omega⟩)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  cases second
  · exact e.1
  · exact e.2

theorem mergeGrid {i m n} (a : Known i m) (b : Known (i+m) n) :
    Known i (m+n) := by
  intro k lo hi
  by_cases p : k < i+m
  · exact a k lo p
  · exact b k (by omega) (by omega)

def Clear (g : Guard) :=
  0 < g.q ∧ 0 < (add one (rat g.j 1000)).lo ∧
  0 < (add one (mul (rat g.w g.q) ⟨0,maxZ⟩)).lo

instance (g) : Decidable (Clear g) := by unfold Clear; infer_instance

def validDomain (x : Entry) : Bool :=
  match family x.out.family with
  | none => false
  | some f => decide (Clear (guardOf x f))

theorem corner (a : Int) {z : Int} (lo : 0 ≤ z) (hi : z ≤ maxZ) :
    min (a*0) (a*maxZ) ≤ a*z := by
  by_cases h : a ≤ 0
  · have ht := Int.mul_le_mul_of_nonpos_left h hi
    omega
  · have ht := Int.mul_le_mul_of_nonneg_left lo (by omega : 0 ≤ a)
    omega

theorem denominators {g : Guard} (c : Clear g) {z : I} (h : Enclosed z) :
    0 < g.q ∧ 0 < (add one (rat g.j 1000)).lo ∧
      0 < (add one (mul (rat g.w g.q) z)).lo := by
  obtain ⟨a,b,d⟩ := c
  refine ⟨a,b,Int.lt_of_lt_of_le d ?_⟩
  let w := rat g.w g.q
  apply Int.add_le_add_left
  apply Int.ediv_le_ediv (by decide : 0 < S)
  obtain ⟨l,m,u⟩ := h
  have hl := corner w.lo l (Int.le_trans m u)
  have hu := corner w.lo (Int.le_trans l m) u
  have kl := corner w.hi l (Int.le_trans m u)
  have ku := corner w.hi (Int.le_trans l m) u
  change min (min (w.lo*0) (w.lo*maxZ)) (min (w.hi*0) (w.hi*maxZ)) ≤
    min (min (w.lo*z.lo) (w.lo*z.hi)) (min (w.hi*z.lo) (w.hi*z.hi))
  omega

#print axioms denominators
end Joint104.Literal.AngularCompletion
