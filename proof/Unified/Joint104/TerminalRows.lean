import Unified.Joint104.ParameterCut
import Unified.Joint104.AllRuns

-- Coordinates
namespace Joint104.Literal.Lanes

theorem block_digit (x i : Nat) (h : i < 15) :
    digit (x % cut 1) i = digit x i := by
  have e : B^i*B ∣ cut 1 := by
    rw [← Nat.pow_succ]
    exact Nat.pow_dvd_pow B (by omega : i+1 ≤ 15)
  unfold digit
  rw [←Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ e, Nat.mod_mul_right_div_self]

theorem tile_digit (x i k : Nat) (h : i < 15) :
    value (tile (x / cut k % cut 1)) i = value x (15*k+i) := by
  have e : 1+cut 1+cut 2+cut 3 = 1 + cut 1*(1+cut 1+cut 2) := by decide +kernel
  have t (z : Nat) : tile z % cut 1 = z % cut 1 := by
    unfold tile
    rw [e,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm z,Nat.add_mul_mod_self_left]
  unfold value
  rw [←block_digit (tile _) i h,t,block_digit _ _ h,block_digit _ _ h]
  simp only [digit,cut,Nat.div_div_eq_div_mul,Nat.pow_add]

theorem row_digit {r : List Nat} (hr : ∀ x ∈ r, x < cut 1) (k i : Nat)
    (hk : k < r.length) (hi' : i < 15) :
    digit (joinFour r) (15*k+i) = digit (atLayer r k) i := by
  induction r generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    have e : joinFour (x::xs) = x+cut 1*joinFour xs := rfl
    cases k with
    | zero =>
      rw [e,←block_digit _ _ (by omega),Nat.add_mul_mod_self_left,block_digit _ _ (by omega)]
      simp [atLayer]
    | succ k =>
      have g : (x+cut 1*joinFour xs)/cut 1 = joinFour xs := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < cut 1),
            Nat.div_eq_of_lt (hr x List.mem_cons_self),Nat.zero_add]
      rw [e,show 15*(k+1)+i = 15+(15*k+i) by omega]
      have d (z n) : digit z (15+n) = digit (z / cut 1) n := by
        simp only [digit,Nat.pow_add,Nat.div_div_eq_div_mul,cut,Nat.mul_one]
      rw [d,g]
      exact ih (fun z hz => hr z (List.mem_cons_of_mem _ hz)) k (by simpa using hk)

theorem row_signed {r} (h : encoded r = true) {k i : Nat} (hk : k < 4) (hi' : i < 15) :
    readSigned 64 (joinFour r) (15*k+i) = readSigned 64 (atLayer r k) i := by
  simp only [encoded,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  unfold readSigned
  rw [←digit_shift,←digit_shift,row_digit h.1.1.2 _ _ (by omega) hi']

theorem top_coordinates {xs r} (h : maxTest xs r = true) (i : Nat) (hi' : i < 15) :
    (∀ x ∈ xs, ∀ k < 4, value x (15*k+i) ≤ readSigned 64 (atLayer r 0) i) ∧
    ∃ x ∈ xs, ∃ k < 4, value x (15*k+i) = readSigned 64 (atLayer r 0) i := by
  have t := (top_sound h).2 i (by omega)
  simp only [maxTest,Bool.and_eq_true] at h
  have u := row_signed h.1.1.2 (k:=0) (by decide) hi'
  simp only [Nat.mul_zero,Nat.zero_add] at u
  dsimp only at t
  rw [u] at t
  change (∀ x ∈ xs, ∀ k < 4, value x (15*k+i) ≤ readSigned 64 (atLayer r 0) i) ∧ _
  constructor
  · intro x hx k hk
    rw [←tile_digit _ _ _ hi']
    apply t.1
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩
  obtain ⟨z,hz,eq⟩ := t.2
  obtain ⟨x,hx,hk⟩ := List.mem_flatMap.mp hz
  obtain ⟨k,km,rfl⟩ := List.mem_map.mp hk
  exact ⟨x,hx,k,List.mem_range.mp km,(tile_digit x i k hi').symm.trans eq⟩

#print axioms top_coordinates
end Joint104.Literal.Lanes
namespace Joint104.Literal.Lanes
def Detailed : List Nat → Plan → Prop
  | xs,.maximum r => r.length = 1 ∧ ∀ i < 15,
      (∀ x ∈ xs, ∀ k < 4, value x (15*k+i) ≤ readSigned 64 (atLayer r 0) i) ∧
      ∃ x ∈ xs, ∃ k < 4, value x (15*k+i) = readSigned 64 (atLayer r 0) i
  | xs,.chord r => r.length = 8 ∧ ∀ k < 4, ∀ i < 15,
      let f := fun n => value (atLayer xs n) (15*k+i)
      readSigned 64 (atLayer r k) i = chord 21 f 0 ∧
      readSigned 64 (atLayer r (4+k)) i = chord 21 f 21
  | xs,.split a b =>
      let t := divide 22 xs
      (∀ j < 60, line j t.1 = (scalarSplit 22 (line j xs)).1 ∧
        line j t.2.reverse = (scalarSplit 22 (line j xs)).2.reverse) ∧
      Detailed t.1 a ∧ Detailed t.2.reverse b

theorem detailed_sound {xs p} (h : passes xs p = true) (reg : Regular xs 22) : Detailed xs p := by
  induction p generalizing xs with
  | maximum r => exact ⟨(top_sound h).1,top_coordinates h⟩
  | chord r =>
    have q := exact_of_pass h
    rw [Exact] at q
    simp only [passes,chordTest,Bool.and_eq_true] at h
    rw [Detailed]
    refine ⟨q.1,?_⟩
    intro k hk i hi'
    have t := q.2 (15*k+i) (by omega)
    dsimp only at t
    rw [row_signed h.1.1 hk hi',row_signed h.1.2 hk hi'] at t
    simpa only [atLayer,List.getElem?_drop,List.getElem?_take_of_lt hk] using t
  | split a b ia ib =>
    rw [passes,Bool.and_eq_true] at h
    have m := divide_regular reg
    have rev : Regular (divide 22 xs).2.reverse 22 := by
      simpa only [Regular,List.length_reverse,List.mem_reverse] using m.2
    rw [Detailed]
    refine ⟨?_,ia h.1 m.1,ib h.2 rev⟩
    intro j hj
    have t := split_sound hj reg.2 reg.1
    exact ⟨t.1,by simpa only [line,List.map_reverse] using congrArg List.reverse t.2⟩

def Result (l : Leaf) := VerifiedLeaf l ∧ Detailed l.layers l.plan

theorem checkedLayers {l} (h : leafTest l = true) : Result l := by
  have t := leafSound h
  simp only [leafTest,Bool.and_eq_true] at h
  exact ⟨t,detailed_sound h.2 ⟨t.1,t.2.1⟩⟩
end Joint104.Literal.Lanes

namespace Joint104.Dual
open Literal.Lanes
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

theorem allLayers (b : Nat) : (leaves b).all leafTest = true := by
  unfold leaves
  split
  · exact Leaves.passed01
  · exact Leaves.passed02
  · exact Leaves.passed03
  · exact Leaves.passed04
  · exact Leaves.passed05
  · exact Leaves.passed06
  · exact Leaves.passed07
  · exact Leaves.passed08
  · exact Leaves.passed10
  · exact Leaves.passed11
  · exact Leaves.passed12
  · exact Leaves.passed13
  · exact Leaves.passed14
  · exact Leaves.passed15
  · exact Leaves.passed16
  · exact Leaves.passed17
  · exact Leaves.passed18
  · exact Leaves.passed19
  · exact Leaves.passed20
  · exact Leaves.passed21
  · exact Leaves.passed22
  · exact Leaves.passed23
  · exact Leaves.passed24
  · exact Leaves.passed25
  · exact Leaves.passed26
  · exact Leaves.passed27
  · exact Leaves.passed28
  · exact Leaves.passed29
  · exact Leaves.passed30
  · exact Leaves.passed31
  · exact Leaves.passed32
  · exact Leaves.passed33
  · exact Leaves.passed34
  · exact Leaves.passed35
  · exact Leaves.passed36
  · rfl

theorem terminalRows {b l} (hl : l ∈ leaves b) : Result l :=
  checkedLayers (List.all_eq_true.mp (allLayers b) l hl)

#print axioms terminalRows
end Joint104.Dual
