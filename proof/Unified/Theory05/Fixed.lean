import Unified.Theory05.Original

noncomputable section
namespace Theory05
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

def correctionI (a b : Interval) := sub a (mul (rat 1 131072) b)
def pair (p q : Triple Interval) : Node :=
  (p, ⟨correctionI p.a q.a, correctionI p.b q.b, correctionI p.c q.c⟩)

theorem correction_mem {a b : Interval} {x y : ℝ} (ha : inside a x) (hb : inside b y) :
    inside (correctionI a b) (x-y/131072) := by
  have h := sub_mem ha (mul_mem (rat_mem 1 (by decide : (0:ℤ) < 131072)) hb)
  rw [show x-y/131072 = x-((1:ℤ):ℝ)/((131072:ℤ):ℝ)*y by push_cast; ring]
  exact h

theorem pair_mem {p q : Triple Interval} {x z : Triple ℝ}
    (hp : encloses p x) (hq : encloses q z) :
    encloses (pair p q).2 (corrected x z) :=
  ⟨correction_mem hp.1 hq.1, correction_mem hp.2.1 hq.2.1, correction_mem hp.2.2 hq.2.2⟩

#print axioms pair_mem
end Fixed
end Theory05
