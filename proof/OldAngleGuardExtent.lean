import OldAngleCast

/-! Structural lift of the literal Bounds into the previously proved Extent.
The count and both root intervals remain the original supplied values. -/
noncomputable section
namespace L29Grid.OldAngleSemantic.GuardBridge
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed Theory05.Universal Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

structure Data where
  root : Interval
  count : ℤ
  rhoRoot : Interval

def cap (u : Guard) :=
  add (add (point 1) (L29Grid.posI (rat u.a u.q)))
    (mul (L29Grid.posI (rat u.b0 u.q)) (rat 74 100))

def denom (u : Guard) :=
  mul (rat u.lam u.q) (add (point 1) (neg (rat u.b u.q)))

def stepDen (u : Guard) :=
  mul (mul (rat u.lam u.q) (rat u.b u.q)) (add (point 1) (neg (rat u.b u.q)))

def Bounds (u : Guard) (e : Data) : Prop :=
  0 < (denom u).lo ∧ OldRoot (divide (cap u) (denom u)) e.root ∧
  e.count = up (128*e.root.hi) S ∧ 0 < e.count ∧ e.count < 4096 ∧
  (0 < u.b ∧ 0 < u.j → 0 < (stepDen u).lo ∧
    OldRoot (divide (cap u) (stepDen u)) e.rhoRoot)

def radius (u : Guard) : ℕ := if 0 < u.b ∧ 0 < u.j then 112 else 0

def stepSize (u : Guard) (e : Data) : Interval :=
  if radius u = 0 then point 0 else divInt e.rhoRoot 112

def lambda (u : Guard) := if u.j = 0 then denom u else rat u.lam u.q

def coeff (u : Guard) (e : Data) : Theory05.Fixed.Coeff :=
  ⟨castI (lambda u),castI (rat u.b u.q),castI (rat u.a u.q),
    castI (rat u.b0 u.q),castI (stepSize u e)⟩

variable {x : Entry} {g : Family} {e : Data}

def asExtent (ha : Allowed x g) (hs : Scalar x.out) (hb : Bounds (guardOf x g) e) :
    Extent (asRaw x g (fractions ha hs)) x.out.j where
  root := e.root
  count := e.count
  rhoRoot := e.rhoRoot
  denom_pos := hb.1
  bound := hb.2.1
  count_eq := hb.2.2.1
  count_pos := hb.2.2.2.1
  count_lt := hb.2.2.2.2.1
  rho h := hb.2.2.2.2.2 ((scaled_active_iff ha hs).mp h)

theorem radius_eq (ha : Allowed x g) (hs : Scalar x.out) :
    radius (guardOf x g) = general_radius x.out.j (L29Grid.param (key g) x.out.j) := by
  by_cases h : L29Grid.active (key g) x.out.j
  · rw [radius, ite_eq_left ((scaled_active_iff ha hs).mp h), general_radius, ite_eq_left]
    exact h
  · rw [radius, ite_eq_right (mt (scaled_active_iff ha hs).mpr h), general_radius, ite_eq_right]
    exact h

theorem stepSize_eq (ha : Allowed x g) (hs : Scalar x.out)
    (hb : Bounds (guardOf x g) e) :
    stepSize (guardOf x g) e = oldRho (asExtent ha hs hb) := by
  by_cases h : L29Grid.active (key g) x.out.j
  · rw [stepSize, radius, ite_eq_left ((scaled_active_iff ha hs).mp h),
      ite_eq_right (by decide : (112:ℕ) ≠ 0), oldRho, ite_eq_left h]
    rfl
  · rw [stepSize, radius, ite_eq_right (mt (scaled_active_iff ha hs).mpr h),
      ite_eq_left rfl, oldRho, ite_eq_right h]

theorem coeff_eq (ha : Allowed x g) (hs : Scalar x.out)
    (hb : Bounds (guardOf x g) e) :
    coeff (guardOf x g) e = oldCoeff (asExtent ha hs hb) := by
  rw [coeff,stepSize_eq ha hs hb]
  rfl

theorem coeff_compatible (ha : Allowed x g) (hs : Scalar x.out)
    (hb : Bounds (guardOf x g) e) :
    Theory05.Fixed.compatible (coeff (guardOf x g) e)
      (general_used x.out.j (L29Grid.param (key g) x.out.j)) := by
  rw [coeff_eq ha hs hb]
  exact old_coeff_sound _

theorem count_cutoff (ha : Allowed x g) (hs : Scalar x.out)
    (hb : Bounds (guardOf x g) e) :
    Theory05.Cutoff (L29Grid.param (key g) x.out.j) ((e.count.toNat:ℝ)/128) :=
  extent_cutoff (asExtent ha hs hb) (real_guard ha).l (real_guard ha).b (real_guard ha).b'

/-- Substitution into the ordinary field interface preserves the historical
scaled w in the denominator. This uses no property of a canonical grid. -/
theorem oldDen_eq (h : Fractions x g) (t : Interval) :
    add one (mul (rat (guardOf x g).w (guardOf x g).q) (oldGi t)) =
      oldDen (key g).w t := by
  rw [guard_w_interval h]
  rfl

end L29Grid.OldAngleSemantic.GuardBridge
