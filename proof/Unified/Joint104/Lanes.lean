import Unified.Joint104.Scalar

-- Pinned arithmetic 234891fdba228e276546905b1612ed3ee4dfb8ba

-- Scale
namespace Joint104.Literal

structure Row where
  box : Nat
  index : Nat
  exponent : Nat
  coefficients : Nat
  lowers : Nat

/-- Fixed-width offset binary, column zero least significant. -/
def readSigned (bits data col : Nat) : Int :=
  Int.ofNat ((data >>> (bits * col)) % (2^bits)) - Int.ofNat (2^(bits-1))

def FloorAt (r : Row) (i : Nat) : Prop :=
  let a := readSigned 96 r.coefficients i
  let L := readSigned 320 r.lowers i
  a * 2^224 ≤ L * 2^r.exponent ∧ L * 2^r.exponent < (a+1) * 2^224

instance (r : Row) (i : Nat) : Decidable (FloorAt r i) := by
  unfold FloorAt
  infer_instance

def rowTest (r : Row) := (List.range 19).all fun i => decide (FloorAt r i)
def Scaled (r : Row) := (0 : Int) < 2^r.exponent ∧ ∀ i < 19, FloorAt r i

theorem rowSound (r : Row) (h : rowTest r = true) : Scaled r := by
  unfold rowTest at h
  exact ⟨Int.pow_pos (by decide), fun i hi =>
    of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))⟩

end Joint104.Literal

-- Chord
namespace Joint104.Literal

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

def corners (n m : Nat) (x : Nat → Nat → Int) (a b : Nat) :=
  chord m (fun j => chord n (fun i => x i j) a) b

theorem control_bound (x : Nat → Nat → Int) {n m i j : Nat}
    (hn : 0 < n) (hm : 0 < m) (hi : i ≤ n) (hj : j ≤ m) :
    let A := corners n m x
    (n:Int)*m*x i j ≤ ((n:Int)-i)*(((m:Int)-j)*A 0 0 + (j:Int)*A 0 m) +
      (i:Int)*(((m:Int)-j)*A n 0 + (j:Int)*A n m) := by
  let y := fun a j => chord n (fun i => x i j) a
  have h := Int.mul_le_mul_of_nonneg_left (chord_bound (fun k => x k j) hn hi)
    (show (0:Int) ≤ m by omega)
  rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (m:Int) (n:Int),
      Int.mul_left_comm (m:Int) ((n:Int)-i), Int.mul_left_comm (m:Int) (i:Int)] at h
  exact Int.le_trans h (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left (chord_bound (y 0) hm hj) (by omega))
    (Int.mul_le_mul_of_nonneg_left (chord_bound (y n) hm hj) (by omega)))

#print axioms control_bound
end Joint104.Literal

-- Stream
namespace Joint104.Literal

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
#print axioms raySound
end Joint104.Literal

-- Residual
namespace Joint104.Literal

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
end Joint104.Literal

-- Merge
namespace Joint104.Literal
theorem merge {xs ys : List α} {P : α → Prop} {m n : Nat}
    (a : xs.length = m ∧ ∀ x ∈ xs, P x) (b : ys.length = n ∧ ∀ x ∈ ys, P x) :
    (xs ++ ys).length = m + n ∧ ∀ x ∈ xs ++ ys, P x := by
  rw [List.length_append, a.1, b.1]
  exact ⟨rfl, fun x hx => (List.mem_append.mp hx).elim (a.2 x) (b.2 x)⟩
end Joint104.Literal
namespace Joint104.Literal

structure Checked {α : Type} (P : α → Prop) (n : Nat) where
  data : List α
  valid : data.length = n ∧ ∀ x ∈ data, P x

def Checked.ofProof {α : Type} {xs : List α} {P : α → Prop} {n : Nat}
    (h : xs.length = n ∧ ∀ x ∈ xs, P x) : Checked P n := ⟨xs,h⟩

def Checked.join {α : Type} {P : α → Prop} {m n : Nat}
    (a : Checked P m) (b : Checked P n) : Checked P (m+n) :=
  ⟨a.data ++ b.data, merge a.valid b.valid⟩
end Joint104.Literal

-- Lanes
namespace Joint104.Literal.Lanes

def B : Nat := 2^64
def digit (x i : Nat) := x / B^i % B

theorem nextDigit (x i : Nat) : digit x (i+1) = digit (x/B) i := by
  unfold digit
  rw [Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem digit_add (x y i : Nat)
    (h : ∀ j ≤ i, digit x j + digit y j < B) :
    digit (x+y) i = digit x i + digit y i := by
  have lo := h 0 (Nat.zero_le _)
  simp only [digit, Nat.pow_zero, Nat.div_one] at lo
  induction i generalizing x y with
  | zero =>
    simp only [digit, Nat.pow_zero, Nat.div_one, Nat.add_mod x y, Nat.mod_eq_of_lt lo]
  | succ i ih =>
    have split : (x+y)/B = x/B + y/B := by
      have hx := Nat.mod_add_div x B
      have hy := Nat.mod_add_div y B
      have eq : x+y = (x%B+y%B)+B*(x/B+y/B) := by rw [Nat.mul_add]; omega
      rw [eq, Nat.add_mul_div_left _ _ (by decide : 0 < B), Nat.div_eq_of_lt lo, Nat.zero_add]
    rw [nextDigit, split, nextDigit, nextDigit]
    have hh : ∀ j ≤ i, digit (x/B) j + digit (y/B) j < B := by
      intro j hj
      rw [← nextDigit, ← nextDigit]
      exact h _ (by omega)
    apply ih _ _ hh
    simpa only [digit, Nat.pow_zero, Nat.div_one] using hh 0 (Nat.zero_le _)

theorem digit_mul (x n i : Nat) (h : ∀ j ≤ i, n * digit x j < B) :
    digit (n*x) i = n * digit x i := by
  induction n generalizing i with
  | zero => simp [digit]
  | succ n ih =>
    have h' (j) (hj : j ≤ i) : n * digit x j < B := by
      have m := h j hj
      rw [Nat.succ_mul] at m
      omega
    rw [Nat.succ_mul, Nat.succ_mul, digit_add, ih i h']
    intro j hj
    have m := h j hj
    rw [Nat.succ_mul] at m
    rw [ih j (fun k hk => h' k (by omega))]
    exact m


def ones : Nat := (B^60 - 1)/(B-1)
def hi : Nat := 2^63
def mask : Nat := ones*hi
def bias : Nat := 2^55
def lo : Nat := 2^56
def keep : Nat := ones*(lo-1)

theorem patterns : ∀ i < 60, digit ones i = 1 ∧ digit mask i = hi ∧ digit keep i = lo-1 := by
  have h : (List.range 60).all (fun i =>
      decide (digit ones i = 1 ∧ digit mask i = hi ∧ digit keep i = lo-1)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, List.mem_range, decide_eq_true_eq] using h

theorem digit_shift (x i : Nat) : digit x i = (x >>> (64*i)) % 2^64 := by
  unfold digit B
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem digit_bit (x i j : Nat) :
    (digit x i).testBit j = (decide (j < 64) && x.testBit (64*i+j)) := by
  rw [digit_shift, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem digit_and (x y i : Nat) : digit (x &&& y) i = digit x i &&& digit y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, digit_bit]
  simp [Bool.and_assoc,Bool.and_left_comm]

def Fits (x : Nat) := ∀ i < 60, digit x i < lo
def fits (x : Nat) := x &&& keep == x

theorem fits_sound {x} (h : fits x = true) : Fits x := by
  have eq := beq_iff_eq.mp h
  intro i hi
  conv => lhs; rw [← eq, digit_and, (patterns i hi).2.2]
  exact Nat.and_lt_two_pow _ (by decide)

theorem digit_sub (x y i : Nat) (le : y ≤ x) (h : ∀ j ≤ i, digit y j ≤ digit x j) :
    digit (x-y) i = digit x i - digit y i := by
  induction i generalizing x y with
  | zero =>
    have e := h 0 (by omega)
    simp only [digit, Nat.pow_zero, Nat.div_one] at e ⊢
    have hx := Nat.mod_add_div x B
    have hy := Nat.mod_add_div y B
    have lm := Nat.mod_lt x (by decide : 0 < B)
    have lq : y/B ≤ x/B := Nat.div_le_div_right le
    have prod := Nat.mul_le_mul_left B lq
    have eq : (x%B-y%B)+B*(x/B-y/B) = x-y := by rw [Nat.mul_sub]; omega
    exact ((Nat.div_mod_unique (b:=B) (by decide)).mpr ⟨eq,by omega⟩).2
  | succ i ih =>
    have e := h 0 (by omega)
    simp only [digit, Nat.pow_zero, Nat.div_one] at e
    have hx := Nat.mod_add_div x B
    have hy := Nat.mod_add_div y B
    have lm := Nat.mod_lt x (by decide : 0 < B)
    have lq : y/B ≤ x/B := Nat.div_le_div_right le
    have prod := Nat.mul_le_mul_left B lq
    have eq : (x%B-y%B)+B*(x/B-y/B) = x-y := by rw [Nat.mul_sub]; omega
    have hd := ((Nat.div_mod_unique (b:=B) (by decide)).mpr ⟨eq,by omega⟩).1
    rw [nextDigit,hd,nextDigit,nextDigit]
    apply ih _ _ lq
    intro j hj
    rw [← nextDigit,← nextDigit]
    exact h _ (by omega)

#print axioms fits_sound
end Joint104.Literal.Lanes

-- Compare
namespace Joint104.Literal.Lanes

def Tiny (x : Nat) := x ≤ keep ∧ Fits x

theorem tiny_of_test {x : Nat} (h : fits x = true) : Tiny x := by
  have e : x &&& keep = x := beq_iff_eq.mp h
  exact ⟨e ▸ (show x &&& keep ≤ keep from Nat.and_le_right), fits_sound h⟩

def highBits (x y : Nat) := (mask+x-y) &&& mask

def Safe (x : Nat) := x ≤ mask ∧ ∀ i < 60, digit x i < hi

theorem highBits_at {x y i : Nat} (hx : Safe x) (hy : Safe y) (hi' : i < 60) :
    (highBits x y).testBit (64*i+63) = true ↔ digit y i ≤ digit x i := by
  have offset (k) (hk : k ≤ i) : digit (mask+x) k = hi + digit x k := by
    rw [digit_add, (patterns k (by omega)).2.1]
    intro j hj
    rw [(patterns j (by omega)).2.1]
    have u := hx.2 j (by omega)
    unfold B hi at *
    omega
  have le : y ≤ mask+x := Nat.le_trans hy.1 (Nat.le_add_right _ _)
  have cols (j) (hj : j ≤ i) : digit y j ≤ digit (mask+x) j := by
    rw [offset j hj]
    exact Nat.le_trans (Nat.le_of_lt (hy.2 j (by omega))) (Nat.le_add_right _ _)
  have mb : mask.testBit (64*i+63) = true := by
    have a := digit_bit mask i 63
    rw [(patterns i hi').2.1] at a
    simpa only [show hi.testBit 63 = true by decide +kernel, show decide (63 < 64) = true by decide, Bool.true_and] using a.symm
  unfold highBits
  rw [Nat.testBit_and, mb, Bool.and_true]
  have t := digit_bit (mask+x-y) i 63
  simp only [show decide (63 < 64) = true by rfl, Bool.true_and] at t
  rw [← t, digit_sub _ _ i le cols, offset i (by omega), Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq]
  have u := hx.2 i hi'
  have v := hy.2 i hi'
  unfold hi at *
  omega

def avg (a b : Nat) : Nat := ((a+b+ones) >>> 1) &&& keep

theorem avg_value {a b i} (ha : Fits a) (hb : Fits b) (h : i < 60) :
    digit (avg a b) i = (digit a i + digit b i + 1)/2 := by
  have pair (k) (hk : k ≤ i) : digit (a+b) k = digit a k + digit b k := by
    apply digit_add
    intro j hj
    have u := ha j (by omega)
    have v := hb j (by omega)
    unfold lo at u v
    unfold B
    omega
  have step : digit (a+b+ones) i = digit a i + digit b i + 1 := by
    rw [digit_add, pair _ (by omega), (patterns i h).1]
    intro j hj
    rw [pair j hj, (patterns j (by omega)).1]
    have u := ha j (by omega)
    have v := hb j (by omega)
    unfold lo at u v
    unfold B
    omega
  unfold avg
  rw [digit_and, (patterns i h).2.2]
  unfold lo
  rw [Nat.and_two_pow_sub_one_eq_mod, ← step, digit_shift, digit_shift,
      ← Nat.shiftRight_add, Nat.add_comm 1, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 1]
  have u := ha i h
  have v := hb i h
  rw [digit_shift] at step
  unfold lo at u v
  omega

#print axioms tiny_of_test
#print axioms highBits_at
#print axioms avg_value
end Joint104.Literal.Lanes

-- Lift
namespace Joint104.Literal.Lanes

theorem combo {x y u v : Nat} (hx : Tiny x) (hy : Tiny y) (hu : u ≤ 21) (hv : v ≤ 21) :
    Safe (u*x+v*y) ∧ ∀ i < 60, digit (u*x+v*y) i = u * digit x i + v * digit y i := by
  have f {z m : Nat} (hz : Tiny z) (hm : m ≤ 21) (i) (h : i < 60) :
      digit (m*z) i = m*digit z i ∧ m*digit z i ≤ 21*lo := by
    have l (j) (hj : j < 60) := Nat.mul_le_mul hm (Nat.le_of_lt (hz.2 j hj))
    refine ⟨digit_mul _ _ _ ?_,l i h⟩
    intro j hj
    exact Nat.lt_of_le_of_lt (l j (by omega)) (by decide)
  have g (i) (h : i < 60) :
      digit (u*x+v*y) i = u * digit x i + v * digit y i := by
    rw [digit_add, (f hx hu i h).1,(f hy hv i h).1]
    intro j hj
    have a := f hx hu j (by omega)
    have b := f hy hv j (by omega)
    rw [a.1,b.1]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add a.2 b.2) (by decide)
  refine ⟨⟨?_,?_⟩,g⟩
  · exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul hu hx.1) (Nat.mul_le_mul hv hy.1)) (by decide)
  · intro i hi
    rw [g i hi]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (f hx hu i hi).2 (f hy hv i hi).2) (by decide)

theorem oneTiny : Tiny ones := tiny_of_test (by decide +kernel)

def flags (f : Nat → Nat) (is : List Nat) :=
  is.foldr (fun i r => f i ||| r) 0

theorem witness {f is} (h : flags f is = mask) (j : Nat) (hj : j < 60) :
    ∃ i ∈ is, (f i).testBit (64*j+63) = true := by
  have a := digit_bit mask j 63
  rw [(patterns j hj).2.1] at a
  have b : (flags f is).testBit (64*j+63) = true := by
    rw [h]; simpa only [show hi.testBit 63 = true by decide +kernel, show decide (63 < 64) = true by decide, Bool.true_and] using a.symm
  clear h
  induction is with
  | nil => simp [flags] at b
  | cons x xs ih =>
    change (f x ||| flags f xs).testBit _ = true at b
    rw [Nat.testBit_or,Bool.or_eq_true] at b
    rcases b with e|e
    · exact ⟨x,List.mem_cons_self,e⟩
    · obtain ⟨y,hy,g⟩ := ih e
      exact ⟨y,List.mem_cons_of_mem _ hy,g⟩

theorem ge {x y i} (hx : Safe x) (hy : Safe y) (h : highBits x y = mask) (hi' : i < 60) :
    digit y i ≤ digit x i := by
  apply (highBits_at hx hy hi').mp
  rw [h]
  have a := digit_bit mask i 63
  rw [(patterns i hi').2.1] at a
  simpa only [show hi.testBit 63 = true by decide +kernel, show decide (63 < 64) = true by decide, Bool.true_and] using a.symm

def mix (a b k : Nat) := (21-k)*a + k*b
def lifted (x : Nat → Nat) (a b : Nat) :=
  fits a && fits b && (List.range 22).all (fun i => fits (x i)) &&
  (a+x 21 == b+x 0) &&
  (List.range 22).all (fun i => highBits (mix a b i) (21*x i) == mask) &&
  (flags (fun i => highBits (21*x i + 20*ones) (mix a b i)) (List.range 22) == mask)

def Minimal (x : Nat → Int) (a b : Int) :=
  a-x 0 = b-x 21 ∧
  (∀ i : Nat, i ≤ 21 → 21*x i ≤ (21-i : Int)*a + (i : Int)*b) ∧
  ∃ i : Nat, i ≤ 21 ∧ (21-i : Int)*a + (i : Int)*b ≤ 21*x i + 20

def value (x j : Nat) := (digit x j : Int) - bias

theorem lift_sound {x a b} (h : lifted x a b = true) (j : Nat) (hj : j < 60) :
    Minimal (fun i => value (x i) j) (value a j) (value b j) := by
  simp only [lifted,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hx⟩,e⟩,all⟩,one⟩ := h
  have ta := tiny_of_test ha
  have tb := tiny_of_test hb
  have tx (i) (hi : i ≤ 21) := tiny_of_test (hx i (by omega))
  have castMix (i : Nat) (hi : i ≤ 21) : (digit (mix a b i) j : Int) =
      (21-i : Int)*value a j + (i:Int)*value b j + 21*bias := by
    rw [mix,(combo ta tb (show 21-i ≤ 21 by omega) hi).2 _ hj]
    unfold value
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul,Int.natCast_sub hi]
    grind
  simp only [Minimal]
  refine ⟨?_,?_,?_⟩
  · have u := (combo ta (tx 21 (by decide)) (show 1 ≤ 21 by decide) (show 1 ≤ 21 by decide)).2 j hj
    have v := (combo tb (tx 0 (by decide)) (show 1 ≤ 21 by decide) (show 1 ≤ 21 by decide)).2 j hj
    simp only [Nat.one_mul,e] at u v
    unfold value
    omega
  · intro i hi
    have u := combo ta tb (show 21-i ≤ 21 by omega) hi
    have v := combo (tx i hi) oneTiny (show 21 ≤ 21 by decide) (show 0 ≤ 21 by decide)
    simp only [Nat.zero_mul,Nat.add_zero] at v
    have d := ge u.1 v.1 (all i (by omega)) hj
    have c := castMix i hi
    rw [v.2 j hj] at d
    unfold mix value at *
    omega
  · obtain ⟨i,hi,m⟩ := witness one j hj
    rw [List.mem_range] at hi
    have l : i ≤ 21 := by omega
    have u := combo ta tb (show 21-i ≤ 21 by omega) l
    have v := combo (tx i l) oneTiny (show 21 ≤ 21 by decide) (show 20 ≤ 21 by decide)
    have d := (highBits_at v.1 u.1 hj).mp m
    rw [v.2 j hj,(patterns j hj).1] at d
    have c := castMix i l
    exact ⟨i,l,by unfold mix value at *; omega⟩

theorem peak_le {f : Nat → Int} {n : Nat} {t : Int} (h : ∀ i ≤ n, f i ≤ t) :
    peak f n ≤ t := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    rw [peak]
    exact Int.max_le.mpr ⟨ih (fun i hi => h i (by omega)),h _ (by omega)⟩

theorem minimal_chord {x a b} (h : Minimal x a b) :
    a = chord 21 x 0 ∧ b = chord 21 x 21 := by
  let f := fun i : Nat => 21*x i - (21-i : Int)*x 0 - (i : Int)*x 21
  obtain ⟨shift,all,i,hi,w⟩ := h
  have eq (k : Nat) : (21-k:Int)*a+(k:Int)*b =
      (21-k:Int)*x 0 + (k:Int)*x 21 + 21*(a-x 0) := by grind
  have upper : peak f 21 ≤ 21*(a-x 0) := by
    apply peak_le
    intro k hk
    have u := all k hk
    rw [eq] at u
    dsimp [f]
    omega
  have lower := le_peak f hi
  rw [eq] at w
  have m : 21*(a-x 0) - 20 ≤ peak f 21 := by
    change 21*x i - (21-i : Int)*x 0 - (i:Int)*x 21 ≤ peak f 21 at lower
    omega
  have p : liftBy 21 x = a-x 0 := by
    change -(-peak f 21 / 21) = a-x 0
    omega
  unfold chord
  rw [p]
  omega

theorem lifted_chord {x a b} (h : lifted x a b = true) (j : Nat) (hj : j < 60) :
    value a j = chord 21 (fun i => value (x i) j) 0 ∧
    value b j = chord 21 (fun i => value (x i) j) 21 :=
  minimal_chord (lift_sound h j hj)

#print axioms lifted_chord
end Joint104.Literal.Lanes

-- Amplitude
namespace Joint104.Literal.Lanes

def cut (k : Nat) := B^(15*k)
def joinFour (r : List Nat) : Nat := r.foldr (fun x s => x+cut 1*s) 0

def shift : Nat := ones * (hi-bias)
def decode (r : List Nat) := joinFour r - shift

def encoded (r : List Nat) :=
  r.length == 4 && r.all (fun x => decide (x < cut 1)) &&
  decode r + shift == joinFour r && fits (decode r)

def atLayer (xs : List Nat) (i : Nat) := xs[i]?.getD 0

def chordTest (xs r : List Nat) : Bool :=
  let a := r.take 4
  let b := r.drop 4
  encoded a && encoded b && lifted (atLayer xs) (decode a) (decode b)

def tile (x : Nat) := x*(1+cut 1+cut 2+cut 3)

def maxTest (xs r : List Nat) : Bool :=
  let a := List.replicate 4 (atLayer r 0)
  let y := decode a
  let zs := xs.flatMap fun x => (List.range 4).map fun k => tile (x / cut k % cut 1)
  r.length == 1 && encoded a &&
    zs.all (fun z => fits z && highBits y z == mask) &&
    (zs.foldr (fun z s => highBits z y ||| s) 0 == mask)

def adjacent (xs : List Nat) := List.zipWith avg xs xs.tail

def divide : Nat → List Nat → List Nat × List Nat
  | 0,_ => ([],[])
  | n+1,xs =>
    let t := divide n (adjacent xs)
    (atLayer xs 0 :: t.1, atLayer xs n :: t.2)

inductive Plan where
  | chord (costs : List Nat)
  | maximum (costs : List Nat)
  | split (a b : Plan)

def passes (xs : List Nat) : Plan → Bool
  | .chord r => chordTest xs r
  | .maximum r => maxTest xs r
  | .split a b =>
    let t := divide 22 xs
    passes t.1 a && passes t.2.reverse b

structure Leaf where
  box : Nat
  panel : Nat
  ordinal : Nat
  layers : List Nat
  plan : Plan

def leafTest (l : Leaf) :=
  l.layers.length == 22 && l.layers.all fits && passes l.layers l.plan

end Joint104.Literal.Lanes

-- AmplitudeSound
namespace Joint104.Literal.Lanes

theorem safe_of_test {x} (h : fits x = true) : Safe x :=
  ⟨Nat.le_trans (tiny_of_test h).1 (by decide +kernel),
   fun i hi' => Nat.lt_trans (fits_sound h i hi') (by decide)⟩

theorem midpoint {a b i} (ha : Fits a) (hb : Fits b) (h : i < 60) :
    value (avg a b) i = - ((-value a i - value b i)/2) := by
  unfold value
  rw [avg_value ha hb h]
  omega

theorem avg_fits (a b) : Fits (avg a b) := by
  apply fits_sound
  simp [fits,avg,Nat.and_assoc]

theorem unpack {r} (h : encoded r = true) (j) (hj : j < 60) :
    value (decode r) j = readSigned 64 (joinFour r) j := by
  simp only [encoded,Bool.and_eq_true,beq_iff_eq] at h
  have f (i) (hr : i < 60) : digit shift i = hi-bias := by
    unfold shift
    rw [Nat.mul_comm,digit_mul,(patterns i hr).1,Nat.mul_one]
    intro k hk
    rw [(patterns k (by omega)).1,Nat.mul_one]
    decide
  have d := digit_add (decode r) shift j (by
    intro k hk
    rw [f k (by omega)]
    have u := fits_sound h.2 k (by omega)
    unfold hi bias B lo at *
    omega)
  rw [h.1.2,f j hj] at d
  change value (decode r) j = (Int.ofNat ((joinFour r >>> (64*j)) % 2^64)) - Int.ofNat hi
  rw [←digit_shift]
  simp only [Int.ofNat_eq_natCast]
  unfold value hi bias at *
  omega

def samples (xs : List Nat) :=
  xs.flatMap fun x => (List.range 4).map fun k => tile (x / cut k % cut 1)

def Top (xs r : List Nat) : Prop :=
  r.length = 1 ∧ ∀ j < 60,
    let y := readSigned 64 (joinFour (List.replicate 4 (atLayer r 0))) j
    (∀ z ∈ samples xs, value z j ≤ y) ∧ ∃ z ∈ samples xs, value z j = y

theorem top_sound {xs r} (h : maxTest xs r = true) : Top xs r := by
  simp only [maxTest,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨len,enc⟩,all⟩,ex⟩ := h
  let y := decode (List.replicate 4 (atLayer r 0))
  have sy : Safe y := safe_of_test (by have t := enc; rw [encoded,Bool.and_eq_true] at t; exact t.2)
  refine ⟨len,?_⟩
  intro j hj
  dsimp only
  rw [←unpack enc j hj]
  have mb := digit_bit mask j 63
  rw [(patterns j hj).2.1] at mb
  have bit : mask.testBit (64*j+63) = true := by
    simpa only [show hi.testBit 63 = true by decide +kernel, show decide (63 < 64) = true by decide, Bool.true_and] using mb.symm
  have le (z) (hz : z ∈ samples xs) : value z j ≤ value y j := by
    have e := (highBits_at sy (safe_of_test (all z hz).1) hj).mp (by rw [(all z hz).2]; exact bit)
    unfold value
    omega
  obtain ⟨z,hz,q⟩ := witness (f:=fun z => highBits z y) (is:=samples xs) ex j hj
  have ge := (highBits_at (safe_of_test (all z hz).1) sy hj).mp q
  refine ⟨le,z,hz,Int.le_antisymm (le z hz) ?_⟩
  change value y j ≤ value z j
  unfold value
  omega

def Exact : List Nat → Plan → Prop
  | xs,.maximum r => Top xs r
  | xs,.chord r => r.length = 8 ∧ ∀ j < 60,
      let f := fun i => value (atLayer xs i) j
      readSigned 64 (joinFour (r.take 4)) j = chord 21 f 0 ∧
      readSigned 64 (joinFour (r.drop 4)) j = chord 21 f 21
  | xs,.split a b => Exact (divide 22 xs).1 a ∧ Exact (divide 22 xs).2.reverse b

theorem exact_of_pass {xs p} (h : passes xs p = true) : Exact xs p := by
  induction p generalizing xs with
  | maximum r => exact top_sound h
  | split a b i k =>
    rw [passes,Bool.and_eq_true] at h
    exact ⟨i h.1,k h.2⟩
  | chord r =>
    simp only [passes,chordTest,Bool.and_eq_true] at h
    obtain ⟨⟨a,b⟩,c⟩ := h
    rw [Exact]
    constructor
    · have t := b
      simp only [encoded,Bool.and_eq_true,beq_iff_eq,List.length_drop] at t
      omega
    intro j hj
    dsimp only
    rw [←unpack a j hj,←unpack b j hj]
    exact lifted_chord c j hj

def VerifiedLeaf (l : Leaf) :=
  l.layers.length = 22 ∧ (∀ x ∈ l.layers, Fits x) ∧ Exact l.layers l.plan

theorem leafSound {l} (h : leafTest l = true) : VerifiedLeaf l := by
  simp only [leafTest,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  exact ⟨h.1.1,fun x hx => fits_sound (h.1.2 x hx),exact_of_pass h.2⟩

def single {l} (h : leafTest l = true) : Checked VerifiedLeaf 1 :=
  ⟨[l],rfl,by simpa using leafSound h⟩

end Joint104.Literal.Lanes

#print axioms Joint104.Literal.Lanes.leafSound
