import Std

/- Frozen source excerpts from 97384126, unified-paper/lean-arithmetic-prework/Arithmetic.
Imports replaced by Std, namespace isolated to allow both libraries to coexist.
Scale through readSigned, Chord through chord_bound, Stream through raySound,
Residual through groupSound. No fixed table or cross-toolchain olean is used. -/
namespace Unified.Theory06.Legacy

structure Row where
  box : Nat
  index : Nat
  exponent : Nat
  coefficients : Nat
  lowers : Nat

/-- Fixed-width offset binary, column zero least significant. -/
def readSigned (bits data col : Nat) : Int :=
  Int.ofNat ((data >>> (bits * col)) % (2^bits)) - Int.ofNat (2^(bits-1))

def peak (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | k+1 => max (peak f k) (f (k+1))

theorem le_peak (f : Nat → Int) {i n : Nat} (hi : i ≤ n) : f i ≤ peak f n := by
  induction n with
  | zero => obtain rfl : i = 0 := by omega
            exact Int.le_refl _
  | succ k ih =>
    rw [peak]
    by_cases h : i = k + 1
    · subst i; exact Int.le_max_right _ _
    exact Int.le_trans (ih (by omega)) (Int.le_max_left _ _)

def liftBy (n : Nat) (x : Nat → Int) : Int :=
  -(-peak (fun i => (n : Int)*x i - ((n : Int)-i)*x 0 - (i : Int)*x n) n / (n : Int))

def chord (n : Nat) (x : Nat → Int) (k : Nat) := x k + liftBy n x

theorem chord_bound (x : Nat → Int) {n i : Nat} (hn : 0 < n) (hi : i ≤ n) :
    (n : Int)*x i ≤ ((n : Int)-i)*chord n x 0 + (i : Int)*chord n x n := by
  let f := fun k : Nat => (n : Int)*x k - ((n : Int)-k)*x 0 - (k : Int)*x n
  have h := le_peak f hi
  have h' := Int.ediv_mul_le (-peak f n) (b := (n : Int)) (by omega)
  have aux : peak f n ≤ (n : Int) * liftBy n x := by
    rw [Int.mul_comm, liftBy, Int.neg_mul]
    change peak f n ≤ -(-peak f n / (n:Int) * n)
    omega
  change (n : Int)*x i - ((n : Int)-i)*x 0 - (i : Int)*x n ≤ peak f n at h
  unfold chord
  rw [Int.mul_add, Int.mul_add, Int.sub_mul _ _ (liftBy n x)]
  omega

structure Interval where
  id : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  extra : Nat

structure Dual where
  band : Interval
  count : Nat
  data : Nat

/-- Each digit has a ten-bit row index followed by a 46-bit weight. -/
def pairs (bound data : Nat) : Nat → Bool
  | 0 => data == 0
  | k+1 => decide (data % 1024 < bound) && decide (1024 ≤ data % 2^56) &&
      pairs bound (data / 2^56) k

def Weights (bound data n : Nat) : Prop :=
  (data / (2^56)^n = 0) ∧ ∀ i < n,
    let z := data / (2^56)^i % 2^56
    z % 1024 < bound ∧ 0 < z / 1024

theorem pairsSound (b v n : Nat) (h : pairs b v n = true) : Weights b v n := by
  induction n generalizing v with
  | zero =>
    simp [pairs] at h
    simp [Weights, h]
  | succ k ih =>
    simp only [pairs, Bool.and_eq_true, decide_eq_true_eq] at h
    have e := ih (v / 2^56) h.2
    constructor
    · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact e.1
    intro i hi
    cases i with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one]
      obtain ⟨⟨h₁,h₂⟩,_⟩ := h
      omega
    | succ i =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact e.2 i (by omega)

def BandOK (x : Interval) (u v : Nat) : Prop :=
  x.id < 67 ∧ 0 < v ∧ 0 < x.b ∧ x.a * v = u * x.b ∧
  (if x.d = 0 then x.c = 0 ∧ x.extra = (if x.a = 0 then 0 else 6)
   else x.a * x.d < x.c * x.b ∧ x.extra = 13)

instance (x : Interval) (u v : Nat) : Decidable (BandOK x u v) := by
  unfold BandOK
  infer_instance

def chain (size u v : Nat) : List Dual → Bool
  | [] => v == 0
  | x::xs => decide (BandOK x.band u v) &&
    pairs (size + x.band.extra) x.data x.count &&
    chain size x.band.c x.band.d xs

inductive Covers (size : Nat) : Nat → Nat → List Dual → Prop where
  | stop (u : Nat) : Covers size u 0 []
  | step {u v : Nat} {x : Dual} {xs : List Dual} :
    BandOK x.band u v → Weights (size + x.band.extra) x.data x.count →
    Covers size x.band.c x.band.d xs → Covers size u v (x::xs)

theorem chainSound (size u v : Nat) (xs : List Dual) (h : chain size u v xs = true) :
    Covers size u v xs := by
  induction xs generalizing u v with
  | nil => simp [chain] at h; subst v; exact .stop _
  | cons x xs ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .step h.1.1 (pairsSound _ _ _ h.1.2) (ih _ _ h.2)

structure Ray where
  box : Nat
  size : Nat
  duals : List Dual

def rayTest (x : Ray) := chain x.size 0 1 x.duals
def ValidRay (x : Ray) := Covers x.size 0 1 x.duals
theorem raySound (x : Ray) : rayTest x = true → ValidRay x := chainSound _ _ _ _

def component (r i : Nat) := readSigned 64 r i

def expand (drop : Bool) (r i : Nat) : Int :=
  if i = 5 && drop then 0
  else if i < 2 then component r i
  else if 3 ≤ i ∧ i ≤ 12 then component r (i-1)
  else if i = 14 then component r 12
  else 0

def signs (r : Nat) := [2,3,13,14].all (fun i => decide (component r i < 0))

def aligned (box : Nat) : List Row → Nat → Bool
  | [], z => z == 0
  | x::xs, z => x.box == box && x.index == z%1024 && aligned box xs (z / 2^56)

def weighted (i : Nat) : List Row → Nat → Int
  | [], _ => 0
  | x::xs, z =>
    Int.ofNat (z % 2^56 / 1024) * readSigned 96 x.coefficients i +
      weighted i xs (z / 2^56)

/-- Finite affine endpoint inequalities, after multiplying by positive denominators. -/
def Affine (x : Interval) (h : Nat → Int) : Prop :=
  let b := max (h 2) 0 + max (h 13) 0 + max (h 15) 0
  let a := h 0 + ([6,9,11,14,16,17,18].map fun i => max (h i) 0).sum
  let d := h 1 + b + ([7,8,10,12].map fun i => max (h i) 0).sum
  h 3 ≤ 0 ∧ h 4 ≤ 0 ∧ h 5 + 3*b ≤ 0 ∧
  a*x.b + d*x.a ≤ 0 ∧
  (if x.d = 0 then d ≤ 0 else a*x.d + d*x.c ≤ 0)

instance (x : Interval) (h : Nat → Int) : Decidable (Affine x h) := by
  unfold Affine
  infer_instance

def WholeRay (xs : List Row) (drop : Bool) (r : Nat) (ray : Ray) : Prop :=
  match ray.duals with
  | [d] => d.band.a = 0 ∧ d.band.d = 0 ∧ d.band.extra = 0 ∧
    d.count = xs.length ∧ aligned ray.box xs d.data = true ∧
    Affine d.band (fun i => 2^43 * expand drop r i - weighted i xs d.data)
  | _ => False

instance (xs : List Row) (drop : Bool) (r : Nat) (ray : Ray) :
    Decidable (WholeRay xs drop r ray) := by
  unfold WholeRay
  split <;> infer_instance

def dropFive (rs : List Nat) := rs.any fun r => decide (0 ≤ component r 4)

def groupTest (xs : List Row) (rs : List Nat) (rays : List Ray) : Bool :=
  decide (rs.length = 8) && decide (rays.length = 8) && rs.all signs &&
  (rs.zip rays).all fun z => decide (WholeRay xs (dropFive rs) z.1 z.2)

theorem groupSound {xs rs rays} (h : groupTest xs rs rays = true) :
    rs.length = 8 ∧ rays.length = 8 ∧
    (∀ r ∈ rs, ∀ i ∈ [2,3,13,14], component r i < 0) ∧
    ∀ z ∈ rs.zip rays, WholeRay xs (dropFive rs) z.1 z.2 := by
  simp only [groupTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, signs] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

end Unified.Theory06.Legacy
