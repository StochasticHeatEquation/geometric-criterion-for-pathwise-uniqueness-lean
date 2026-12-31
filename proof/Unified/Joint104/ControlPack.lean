import Unified.Joint104.CutProgram

namespace Joint104.Literal.Width
open Fixed
def quantized (a b : List Int) := (List.zipWith (·*·) a b).sum / S
end Joint104.Literal.Width

-- Upstream/Pivot
namespace Joint104.Literal.ControlPack
open Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def decode (x i : Nat) : Int := (digit x i:Int)-2^230

/-- Check register i of a 110-register word against the source Int64.
The sign bit flip is exactly the archive convention. -/
def same (i a x q : Nat) :=
  ((a >>> (i*512)) % 2^512) + 2^237 ==
    (((x ^^^ Lanes.mask) >>> (64*q)) % 2^64)*2^174 + 2^230

theorem same_iff {i a x q} (e : same i a x q = true) :
    decode a i = Table.entry x q * 2^174 := by
  rw [same,beq_iff_eq,Nat.mul_comm i,← digit_shift,← Lanes.digit_shift] at e
  unfold decode Table.entry readSigned
  rw [← Lanes.digit_shift]
  rw [Int.sub_mul]
  change _ = (Lanes.digit (x ^^^ Lanes.mask) q:Int) * 2^174 - (2:Int)^63 * 2^174
  omega

end Joint104.Literal.ControlPack

-- Upstream/Limits
namespace Joint104.Literal.ControlPack
open Block
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 1024

def bands := (B^110-1)/(B-1)
theorem band_one : ∀ i < 110, digit bands i = 1 := by
  have h : (List.range 110).all (fun i => digit bands i == 1) = true := by decide +kernel
  simpa only [List.all_eq_true,List.mem_range,beq_iff_eq] using h

theorem constant (n i : Nat) (h : n < B) (hi : i < 110) :
    digit (n*bands) i = n := by
  rw [digit_mul,band_one _ hi,Nat.mul_one]
  intro j hj
  rwa [band_one _ (by omega),Nat.mul_one]

def Safe (x : Nat) := ∀ i < 110, digit x i < 2^504
theorem safe_const {n : Nat} (h : n < 2^504) : Safe (n*bands) := by
  intro i hi
  rw [constant _ _ (by unfold B;omega) hi]
  exact h

theorem safe_add {x y} (a : Safe x) (b : Safe y) {i} (hi : i < 110) :
    digit (x+y) i = digit x i + digit y i := by
  apply digit_add
  intro j hj
  have := a j (by omega)
  have := b j (by omega)
  unfold B
  omega

/-- Exact subtraction as long as the difference is checked small.
This also detects a borrow between any adjacent pair of registers. -/
def diff (x y n : Nat) := (x-y)+y == x && small n (x-y)
theorem difference {x y n i} (h : diff x y n = true)
    (hn : 2^n ≤ 2^504) (a : Safe y) (hi : i < 110) :
    digit (x-y) i < 2^n ∧ digit (x-y) i + digit y i = digit x i := by
  simp only [diff,Bool.and_eq_true,beq_iff_eq] at h
  have f := bound (Nat.le_trans hn (by decide : 2^504 ≤ B)) h.2
  have g : Safe (x-y) := fun j hj => Nat.lt_of_lt_of_le (f j (by omega)) hn
  exact ⟨f i (by omega),(safe_add g a hi).symm.trans (congrArg (fun z => digit z i) h.1)⟩

def tight (m v : Nat) :=
  decide (m < 2^230) && small 231 v &&
  diff v ((2^230-m)*bands) 231 && diff ((2^230+m)*bands) v 231

theorem tight_ok {m v} (h : tight m v = true) :
    Bound 231 v ∧ ∀ i < 110, (decode v i).natAbs ≤ m := by
  simp only [tight,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm,hv⟩,l⟩,r⟩ := h
  have b := bound (by decide : 2^231 ≤ B) hv
  refine ⟨b,?_⟩
  intro i hi
  have a := (difference l (by decide) (safe_const (by omega)) hi).2
  have c := (difference r (by decide) (fun j hj => Nat.lt_trans (b j (by omega)) (by decide)) hi).2
  rw [constant _ _ (by unfold B;omega) hi] at a c
  unfold decode
  omega

theorem shift224 (x i : Nat) (hi : i < 110) (h : digit x i < 2^455) :
    digit ((x >>> 224) &&& mask 231) i = digit x i / 2^224 := by
  rw [← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_and,mask,const_digit _ _ (by decide) (by omega),Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight, digit_bit, digit_bit, Nat.testBit_shiftRight]
  by_cases q : j < 231
  · simp [q,show j < 512 by omega,show 224+j < 512 by omega, Nat.add_left_comm]
  · have w : (digit x i).testBit (224+j) = false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    rw [digit_bit] at w
    simp [q,w]

theorem shift_int {a z : Int} (e : a = z + 2^454) :
    a / 2^224 - 2^230 = z / Fixed.S := by
  unfold Fixed.S; omega
#print axioms shift224
end Joint104.Literal.ControlPack

-- Upstream/Packed
namespace Joint104.Literal.ControlPack
open Block
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

def Ready (vs : List Nat) := ∀ v ∈ vs, Bound 231 v

def weights (r : List Int) := r.map (fun x => (x+2^240).toNat)

def unscaled (vs ws : List Nat) :=
  (dot vs ws + (vs.length*2^470+2^454)*bands,
   dot vs (List.replicate vs.length 1)*2^240 + (ws.sum*2^230)*bands)

def value (r : List Int) (vs : List Nat) :=
  let p := unscaled vs (weights r)
  ((p.1-p.2) >>> 224) &&& mask 231

def eligible (r : List Int) (n : Nat) :=
  let ws := weights r
  ws.length == n && decide (n < 2^10 ∧ ws.sum < 2^250) &&
    r.all (fun z => decide (-(2^240:Int) ≤ z))

def accepts (m : Nat) (r : List Int) (vs : List Nat) :=
  let p := unscaled vs (weights r)
  eligible r vs.length && diff p.1 p.2 455 && tight m (value r vs)

def readRow (i : Nat) (vs : List Nat) := vs.map fun x => decode x i

theorem product_sum {r : List Int} (a : ∀ x ∈ r, -(2^240:Int) ≤ x) (i) (vs : List Nat) :
    (Transform.corrected i vs (weights r)).sum =
      (List.zipWith (·*·) (readRow i vs) r).sum := by
  induction vs generalizing r with
  | nil => simp [Transform.corrected,readRow]
  | cons x xs ih =>
    cases r with
    | nil => simp [weights, Transform.corrected]
    | cons y ys =>
      have h : ((y+2^240).toNat:Int)-2^240=y := by have := a y List.mem_cons_self; omega
      have e := ih (r:=ys) (fun z hz => a z (List.mem_cons_of_mem _ hz))
      simp only [Transform.corrected,readRow,weights,List.map_cons,List.zip_cons_cons,
        List.zipWith_cons_cons,List.sum_cons] at e ⊢
      rw [h,e,Int.mul_comm y]
      rfl

theorem unscaled_ok {vs ws} (a : Ready vs)
    (l : ws.length = vs.length) (n : vs.length < 2^10) (s : ws.sum < 2^250)
    {i} (hi : i < 110) :
    Safe (unscaled vs ws).2 ∧
    (digit (unscaled vs ws).1 i : Int) - digit (unscaled vs ws).2 i =
      (Transform.corrected i vs ws).sum + 2^454 := by
  let t := List.replicate vs.length 1
  have u : t.sum = vs.length := by simp [t]
  have f := Transform.dot_exact a l.symm s
  have g := Transform.dot_exact (ws:=t) a (by simp [t]) (by rw [u]; omega)
  have r : Safe (dot vs ws) := fun j hj => by
    have := (f j (by omega)).1
    omega
  have d (j) (hj : j < 110) : digit (dot vs t) j < 2^241 := by
    have b := (g j (by omega)).1
    rw [u] at b
    omega
  have eq (j) (hj : j < 110) : digit (dot vs t*2^240) j = digit (dot vs t) j*2^240 := by
    rw [Nat.mul_comm,Nat.mul_comm _ (2^240),digit_mul]
    intro k hk
    have := d k (by omega)
    unfold B
    omega
  have w : Safe (dot vs t*2^240) := by
    intro j hj
    rw [eq _ hj]
    have := d j hj
    omega
  have c : Safe ((ws.sum*2^230)*bands) := safe_const (by omega)
  have p : Safe ((vs.length*2^470+2^454)*bands) := safe_const (by omega)
  constructor
  · intro j hj
    dsimp only [unscaled]
    rw [safe_add w c hj,eq _ hj,constant _ _ (by unfold B;omega) hj]
    have := d j hj
    omega
  · dsimp only [unscaled]
    rw [safe_add r p hi,safe_add w c hi,eq _ hi,
      constant _ _ (by unfold B;omega) hi,constant _ _ (by unfold B;omega) hi,
      ← Transform.centered a l.symm s (by omega) i (by omega)]
    unfold Transform.center
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.mul_sub,t]
    omega

theorem accepted {m vs r} (a : Ready vs) (e : accepts m r vs = true) :
    vs.length = r.length ∧ Bound 231 (value r vs) ∧
    ∀ i < 110, decode (value r vs) i = Width.quantized (readRow i vs) r ∧
      (decode (value r vs) i).natAbs ≤ m := by
  simp only [accepts,eligible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  obtain ⟨⟨⟨⟨l,n,s⟩,b⟩,d⟩,g⟩ := e
  refine ⟨by simpa [weights] using l.symm,(tight_ok g).1,?_⟩
  intro i hi
  refine ⟨?_,(tight_ok g).2 i hi⟩
  obtain ⟨u,h⟩ := unscaled_ok a l n s hi
  obtain ⟨w,c⟩ := difference d (by decide) u hi
  rw [product_sum b] at h
  unfold decode value Width.quantized
  dsimp only
  rw [shift224 _ _ hi w,Int.natCast_ediv]
  apply shift_int
  omega
#print axioms accepted
end Joint104.Literal.ControlPack
