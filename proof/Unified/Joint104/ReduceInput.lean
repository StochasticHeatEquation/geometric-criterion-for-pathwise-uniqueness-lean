import Unified.Joint104.WeightRows

-- Upstream/ReductionInput
namespace Joint104.Literal.Upstream
open Fixed Block
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1024

/-- A right operand row stores its lower endpoints with offset 2^230 and
the 247 nonnegative interval widths in separate words. -/
def rightEntry (j : Nat) (x : Nat × Nat) : I :=
  let a := (digit x.1 j : Int)-2^230
  ⟨a,a+digit x.2 j⟩

def leftEntry (x : Nat × Nat) : I :=
  let a := (x.1:Int)-2^239
  ⟨a,a+x.2⟩

def diff (x y n : Nat) := (x-y)+y == x && small n (x-y)

def short (x : Nat) := ∀ j < 247, digit x j < 2^240

theorem short_of_bound {x} (b : Bound 231 x) : short x :=
  fun j hj => Nat.lt_trans (b j hj) (by decide)

theorem comparison {x y} (a : short y) (h : diff x y 231 = true) {j} (hj : j < 247) :
    digit y j ≤ digit x j := by
  simp only [diff,Bool.and_eq_true,beq_iff_eq] at h
  have e := short_of_bound (Block.bound (by decide) h.2)
  have g := digit_add (x-y) y j (fun i hi => by
    have := e i (by omega)
    have := a i (by omega)
    unfold B
    omega)
  rw [h.1] at g
  omega

def rightTest (f n : Nat) (v : Nat × Nat) :=
  decide (f < 2^230 ∧ n < 2^230) && small 231 v.1 && small 231 v.2 &&
  diff v.1 ((2^230-n)*ones) 231 && diff ((2^230+n)*ones) (v.1+v.2) 231 &&
  diff (f*ones) v.2 231

theorem right_ok {f n v} (a : rightTest f n v = true) :
    Bound 231 v.1 ∧ ∀ j < 247, permitted (rightEntry j v) f n := by
  simp only [rightTest,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨hf,hn⟩,u⟩,w⟩,l⟩,r⟩,d⟩ := a
  have b := Block.bound (by decide : 2^231 ≤ B) u
  have c := Block.bound (by decide : 2^231 ≤ B) w
  have t (j) (hj : j < 247) : digit (v.1+v.2) j = digit v.1 j + digit v.2 j := by
    apply digit_add
    intro i hi
    have := b i (by omega)
    have := c i (by omega)
    unfold B
    omega
  have s : short (v.1+v.2) := by
    intro j hj
    rw [t j hj]
    have := b j hj
    have := c j hj
    omega
  have k : short ((2^230-n)*ones) := by
    intro i hi
    rw [const_digit (2^230-n) i (by unfold B;omega) hi]
    omega
  refine ⟨b,?_⟩
  intro j hj
  have h₀ := comparison k l hj
  have h₁ := comparison s r hj
  have h₂ := comparison (short_of_bound c) d hj
  rw [const_digit (2^230-n) j (by unfold B;omega) hj] at h₀
  rw [const_digit (2^230+n) j (by unfold B;omega) hj] at h₁
  rw [const_digit f j (by unfold B;omega) hj] at h₂
  rw [t j hj] at h₁
  dsimp only [rightEntry,permitted]
  omega

def Right (bs : List (Nat × Nat)) (f n : Nat) :=
  bs.length = 1710 ∧ ∀ b ∈ bs, Bound 231 b.1 ∧ ∀ j < 247, permitted (rightEntry j b) f n

theorem rightData {bs f n} (l : List.length bs = 1710)
    (a : bs.all (rightTest f n) = true) : Right bs f n :=
  ⟨l,fun _ h => right_ok (List.all_eq_true.mp a _ h)⟩

def leftTest (e m : Nat) (as' : List (Nat × Nat)) :=
  as'.length == 1710 && decide ((as'.map Prod.fst).sum < 2^250) &&
    as'.all (fun x => decide (permitted (leftEntry x) e m))

def Left (as' : List (Nat × Nat)) (e m : Nat) :=
  as'.length = 1710 ∧ (as'.map Prod.fst).sum < 2^250 ∧ ∀ a ∈ as', permitted (leftEntry a) e m

theorem leftData {as' e m} (a : leftTest e m as' = true) : Left as' e m := by
  simpa only [leftTest,Left,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,
    decide_eq_true_eq,and_assoc] using a
#print axioms rightData
end Joint104.Literal.Upstream
