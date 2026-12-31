import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- Arithmetic only, adapted from Theory05 at 1f290c377 (Envelope, Fixed, Raw, Basic).
The independent group trees cannot import each other's .olean files. -/
namespace Unified.Theory07.Grid

structure Interval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr
def inside (i : Interval) (x : ℝ) : Prop :=
  (i.lo : ℝ) / 2^224 ≤ x ∧ x ≤ (i.hi : ℝ) / 2^224


namespace Fixed
def S : ℤ := 2^224
def up (a b : ℤ) := -((-a)/b)
def point (a : ℤ) : Interval := ⟨a*S,a*S⟩
def add (x y : Interval) : Interval := ⟨x.lo+y.lo,x.hi+y.hi⟩
def neg (x : Interval) : Interval := ⟨-x.hi,-x.lo⟩
def sub (x y : Interval) := add x (neg y)
def mul (x y : Interval) : Interval :=
  ⟨min (min (x.lo*y.lo) (x.lo*y.hi)) (min (x.hi*y.lo) (x.hi*y.hi)) / S,
   up (max (max (x.lo*y.lo) (x.lo*y.hi)) (max (x.hi*y.lo) (x.hi*y.hi))) S⟩
def rat (a q : ℤ) : Interval := ⟨(point a).lo/q, up (point a).hi q⟩

theorem scaled {x : ℝ} {a : Interval} :
    inside a x ↔ (a.lo:ℝ) ≤ x*S ∧ x*S ≤ (a.hi:ℝ) := by
  unfold inside S
  simp only [Int.cast_pow, Int.cast_ofNat]
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]

theorem floor_bound (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ):ℝ) * b ≤ (a:ℝ) := by
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem ceil_bound (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a:ℝ) ≤ (up a b:ℝ) * b := by
  have h := floor_bound (-a) hb
  unfold up
  push_cast at *
  linarith

private theorem scaled_rat (a c : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a*c/b : ℤ):ℝ) ≤ (a:ℝ)/b*c ∧ (a:ℝ)/b*c ≤ (up (a*c) b:ℝ) := by
  have h : (0:ℝ) < b := by exact_mod_cast hb
  have hl := floor_bound (a*c) hb
  have hu := ceil_bound (a*c) hb
  rw [Int.cast_mul] at hl hu
  rw [div_mul_eq_mul_div, le_div_iff₀ h, div_le_iff₀ h]
  exact ⟨hl,hu⟩

theorem rat_mem (a : ℤ) {b : ℤ} (hb : 0 < b) : inside (rat a b) ((a:ℝ)/b) :=
  scaled.mpr (scaled_rat a S hb)

theorem add_mem {x y : ℝ} {a b : Interval} (ha : inside a x) (hb : inside b y) :
    inside (add a b) (x+y) := by
  rw [scaled] at *
  simp only [add, Int.cast_add, add_mul]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem sub_mem {x y : ℝ} {a b : Interval} (ha : inside a x) (hb : inside b y) :
    inside (sub a b) (x-y) := by
  rw [sub_eq_add_neg]
  apply add_mem ha
  rw [scaled] at *
  simp only [neg,Int.cast_neg,neg_mul]
  exact ⟨neg_le_neg hb.2,neg_le_neg hb.1⟩

private theorem corners {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
    x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have edge (t : ℝ) : min (t*c) (t*d) ≤ t*y ∧ t*y ≤ max (t*c) (t*d) := by
    rcases le_total 0 t with ht|ht
    · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left hy.1 ht),
        (mul_le_mul_of_nonneg_left hy.2 ht).trans (le_max_right ..)⟩
    · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left hy.2 ht),
        (mul_le_mul_of_nonpos_left hy.1 ht).trans (le_max_left ..)⟩
  rcases le_total 0 y with h|h
  · exact ⟨(min_le_left ..).trans ((edge a).1.trans (mul_le_mul_of_nonneg_right hx.1 h)),
      (mul_le_mul_of_nonneg_right hx.2 h).trans ((edge b).2.trans (le_max_right ..))⟩
  · exact ⟨(min_le_right ..).trans ((edge b).1.trans (mul_le_mul_of_nonpos_right hx.2 h)),
      (mul_le_mul_of_nonpos_right hx.1 h).trans ((edge a).2.trans (le_max_left ..))⟩

theorem mul_mem {x y : ℝ} {a b : Interval} (ha : inside a x) (hb : inside b y) :
    inside (mul a b) (x*y) := by
  rw [scaled] at *
  have hs : 0 < S := by unfold S; positivity
  have hs' : (0:ℝ) < S := by exact_mod_cast hs
  have h := corners ha hb
  rw [show x*S*(y*S) = x*y*S*S by ring] at h
  constructor
  · apply le_of_mul_le_mul_right _ hs'
    refine (floor_bound _ hs).trans ?_
    push_cast
    exact h.1
  · apply le_of_mul_le_mul_right _ hs'
    refine le_trans ?_ (ceil_bound _ hs)
    push_cast
    exact h.2


theorem point_mem (n : ℤ) : inside (point n) (n:ℝ) := by
  rw [scaled]
  simp only [point,Int.cast_mul,le_refl,and_self]

theorem neg_mem {x : ℝ} {a : Interval} (ha : inside a x) : inside (neg a) (-x) := by
  rw [scaled] at *
  simp only [neg,Int.cast_neg,neg_mul]
  exact ⟨neg_le_neg ha.2,neg_le_neg ha.1⟩


set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def one := point 1
def inv (x : Interval) : Interval := ⟨S*S/x.hi, up (S*S) x.lo⟩
def divide (x y : Interval) := mul x (inv y)
def divInt (x : Interval) (k : ℤ) : Interval := ⟨x.lo/k,up x.hi k⟩

theorem scale_pos : (0:ℝ) < S := by norm_num [S]
theorem one_mem : inside one 1 := by simpa [one] using point_mem 1

theorem ordered {a : Interval} {x : ℝ} (ha : inside a x) : a.lo ≤ a.hi := by
  rw [scaled] at ha
  exact_mod_cast ha.1.trans ha.2

theorem inv_mem {a : Interval} {x : ℝ} (ha : inside a x) (hp : 0 < a.lo) :
    inside (inv a) x⁻¹ := by
  rw [scaled] at *
  have hp' : (0:ℝ) < a.lo := by exact_mod_cast hp
  have hx := hp'.trans_le ha.1
  have ht := hx.trans_le ha.2
  have hs := scale_pos
  have h₁ := floor_bound (S*S) (hp.trans_le (by exact_mod_cast ha.1.trans ha.2 : a.lo ≤ a.hi))
  have h₂ := ceil_bound (S*S) hp
  rw [Int.cast_mul] at h₁ h₂
  have eq : x⁻¹ * S = (S:ℝ)*S/(x*S) := by
    have xx : 0 < x := pos_of_mul_pos_left hx hs.le
    field_simp
  rw [eq]
  exact ⟨((le_div_iff₀ ht).mpr h₁).trans
      (div_le_div_of_nonneg_left (by positivity) hx ha.2),
    (div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ (S:ℝ)*S) hp' ha.1).trans
      ((div_le_iff₀ hp').mpr h₂)⟩

theorem divide_mem {a b : Interval} {x y : ℝ} (ha : inside a x) (hb : inside b y)
    (hp : 0 < b.lo) : inside (divide a b) (x/y) := by
  rw [div_eq_mul_inv]
  exact mul_mem ha (inv_mem hb hp)

theorem divInt_mem {a : Interval} {x : ℝ} (ha : inside a x) {k : ℤ} (hk : 0 < k) :
    inside (divInt a k) (x/(k:ℝ)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [scaled] at *
  rw [div_mul_eq_mul_div,le_div_iff₀ hk',div_le_iff₀ hk']
  exact ⟨(floor_bound a.lo hk).trans ha.1,ha.2.trans (ceil_bound a.hi hk)⟩

theorem atPoint (n : ℤ) : inside ⟨n,n⟩ ((n:ℝ)/S) := by
  rw [scaled,div_mul_cancel₀ _ scale_pos.ne']
  exact ⟨le_rfl,le_rfl⟩

theorem ends {a : Interval} {x : ℝ} (h : inside a x) :
    (a.lo:ℝ)/S ≤ x ∧ x ≤ (a.hi:ℝ)/S := by
  rw [div_le_iff₀ scale_pos,le_div_iff₀ scale_pos]
  exact scaled.mp h

#print axioms mul_mem
#print axioms inv_mem
end Fixed
end Unified.Theory07.Grid
