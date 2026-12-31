import L18A21Historic
import Unified.Joint104.Shift

noncomputable section
namespace L18Link19.Direct.TangentProof
open Joint104 Joint104.Literal Joint104.Literal.Fixed
open Unified.Theory07
open SHEUnified.Group24
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
local instance : Add I := ⟨add⟩
local instance : Mul I := ⟨mul⟩
local instance : Neg I := ⟨neg⟩
local instance : Sub I := ⟨fun x y => add x (neg y)⟩
local instance : Div I := ⟨divide⟩

def PowerSound : Prop := ∀ {a b z : I} {x y : ℝ},
  Mem a x → Mem b y → Power.power? a b = some z → Mem z (x^y)

theorem rat_mem {a q : ℤ} (hq : 0 < q) : Mem (Shift.rat a q) ((a:ℝ)/q) :=
  (point_ok a).int hq

theorem boundN_mem {x : Shift.Bound} (hd : 0 < x.d) :
    Mem x.N ((x.n:ℝ)/x.d) := by
  simpa only [Shift.Bound.N,Int.cast_natCast] using (point_ok x.n).int (d:=(x.d:ℤ)) (by exact_mod_cast hd)

theorem boundE_mem {x : Shift.Bound} (hd : 0 < x.q) :
    Mem x.eps ((x.e:ℝ)/x.q) := by
  simpa only [Shift.Bound.eps,Int.cast_natCast] using (point_ok x.e).int (d:=(x.q:ℤ)) (by exact_mod_cast hd)

theorem beta_mem (j : ℕ) : Mem (Power.beta j) ((j:ℝ)/1000) := by
  simpa only [Power.beta,Int.cast_natCast,Int.cast_ofNat] using (point_ok j).int (d:=1000) (by decide)

theorem mem_pos {a : I} {x : ℝ} (h : Mem a x) (hp : 0 < a.lo) : 0 < x :=
  lt_of_lt_of_le (div_pos (by exact_mod_cast hp) (by positivity)) (lower_real h)

theorem max_mem {a b : I} {x y : ℝ} (ha : Mem a x) (hb : Mem b y) :
    Mem (Entropy.upper a b) (max x y) := by
  change ((max a.lo b.lo:ℤ):ℝ)/2^224 ≤ max x y ∧ max x y ≤ ((max a.hi b.hi:ℤ):ℝ)/2^224
  change (a.lo:ℝ)/2^224 ≤ x ∧ x ≤ (a.hi:ℝ)/2^224 at ha
  change (b.lo:ℝ)/2^224 ≤ y ∧ y ≤ (b.hi:ℝ)/2^224 at hb
  rw [Int.cast_max,Int.cast_max, ← max_div_div_right (by positivity : (0:ℝ) ≤ 2^224),
    ← max_div_div_right (by positivity : (0:ℝ) ≤ 2^224)]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

theorem intercept_mem (H : PowerSound) {j : ℕ} {x : Shift.Bound} {s z : I}
    {v : ℝ} (hx : 0 < x.d) (hs : Mem s v) (he : Shift.intercept j x s = some z) :
    Mem z (R7Shift.charge v ((x.n:ℝ)/x.d) ((j:ℝ)/1000)) := by
  by_cases hj : j = 0
  · subst j
    simp [Shift.intercept] at he
    subst z
    simpa [R7Shift.charge] using point_ok 0
  · simp only [Shift.intercept,hj,if_false] at he
    have he' : (0 < (Power.beta j).lo ∧ 0 < (add one (Power.beta j)).lo ∧ 0 < s.lo) ∧ ∃ t,
        Power.power? (divide (mul x.N (divide one (add one (Power.beta j)))) s) (divide one (Power.beta j)) = some t ∧
        mul (mul x.N (add one (neg (divide one (add one (Power.beta j)))))) t = z := by
      simp [guard,Option.bind_eq_some_iff] at he
      exact he
    obtain ⟨⟨hb,hb1,hsp⟩,t,ht,rfl⟩ := he'
    have hbmem := beta_mem j
    have hmem : Mem (divide one (add one (Power.beta j))) (R7Shift.h ((j:ℝ)/1000)) :=
      one_ok.quot (one_ok.add hbmem) hb1
    have hN := boundN_mem hx
    have hv := H ((hN.mul hmem).quot hs hsp) (one_ok.quot hbmem hb) ht
    have hj' : ((j:ℝ)/1000) ≠ 0 := by positivity
    rw [R7Shift.charge,if_neg hj']
    exact (hN.mul (one_ok.sub hmem)).mul hv

#print axioms rat_mem
#print axioms max_mem
#print axioms intercept_mem
end L18Link19.Direct.TangentProof
end
