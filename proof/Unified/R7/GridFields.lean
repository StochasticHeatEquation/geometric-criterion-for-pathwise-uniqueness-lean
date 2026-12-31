import Unified.R7.CertGridV3
import Unified.Theory07.GridPower
import Unified.Theory07.GridAtan
import Mathlib

noncomputable section
namespace L29Grid
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed Real MeasureTheory
open Theory05.Universal
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def castI (a : Interval) : Theory05.Interval := ⟨a.lo,a.hi⟩

theorem cast_mem {a : Interval} {v : ℝ} (h : inside a v) :
    Theory05.inside (castI a) v := h

def ri (r : ℚ) := rat r.num r.den

theorem ri_mem (r : ℚ) : inside (ri r) (r:ℝ) := by
  have h := rat_mem r.num (b := (r.den:ℤ)) (by exact_mod_cast r.den_pos)
  rw [Int.cast_natCast, ← Rat.cast_def] at h
  exact h

def half (a : Interval) := divInt a 2

theorem half_mem {a : Interval} {v : ℝ} (ha : inside a v) : inside (half a) (v/2) := by
  simpa only [half,Int.cast_ofNat] using divInt_mem ha (by decide : (0:ℤ)<2)

def posI (a : Interval) : Interval := ⟨max a.lo 0,max a.hi 0⟩

theorem pos_mem {a : Interval} {v : ℝ} (ha : inside a v) : inside (posI a) (max v 0) := by
  rw [scaled] at ha ⊢
  simp only [posI,Int.cast_max,Int.cast_zero,max_mul_of_nonneg _ _ scale_pos.le,zero_mul]
  exact ⟨max_le_max ha.1 le_rfl,max_le_max ha.2 le_rfl⟩

def pointT (k : ℕ) := rat k 128
def cellT (k : ℕ) : Interval :=
  ⟨(rat ((k:ℤ)-1) 128).lo,(rat ((k:ℤ)+1) 128).hi⟩

theorem point_memT (k : ℕ) : inside (pointT k) ((k:ℝ)/128) := by
  simpa [pointT] using rat_mem (k:ℤ) (by decide : (0:ℤ)<128)

theorem cell_mem (k : ℕ) {t : ℝ} (h : |t-(k:ℝ)/128| ≤ 1/128) : inside (cellT k) t := by
  have lo := (rat_mem ((k:ℤ)-1) (by decide : (0:ℤ)<128)).1
  have hi := (rat_mem ((k:ℤ)+1) (by decide : (0:ℤ)<128)).2
  push_cast at lo hi
  obtain ⟨a,b⟩ := abs_le.mp h
  exact ⟨lo.trans (by linarith),le_trans (by linarith) hi⟩

def H (j : ℕ) := rat 1000 (1000+(j:ℤ))
def A (j : ℕ) := rat (1000-(j:ℤ)) (1000+(j:ℤ))
theorem ha_mem (j : ℕ) :
    inside (H j) (general_hAt j) ∧ inside (A j) (2*general_hAt j-1) := by
  have hp : (0:ℤ)<1000+(j:ℤ) := by omega
  have a := rat_mem 1000 hp
  have b := rat_mem (1000-(j:ℤ)) hp
  push_cast at a b
  have he : general_hAt j = 1000/(1000+(j:ℝ)) := by
    unfold general_hAt
    field_simp
    <;> ring
  have hf : 2*general_hAt j-1 = (1000-(j:ℝ))/(1000+(j:ℝ)) := by
    rw [he]
    field_simp
    <;> ring
  rw [he] at hf
  rw [he,hf]
  exact ⟨a,b⟩

def gi (t : Interval) := Lanes.expI (neg (half (mul t t)))
def wg (w : ℚ) (t : Interval) := mul (ri w) (gi t)
def den (w : ℚ) (t : Interval) := add one (wg w t)
def ui (w : ℚ) (t : Interval) := divide (wg w t) (den w t)
def field (j : ℕ) (w : ℚ) (t : Interval) : Theory05.Fixed.Fields :=
  let U := ui w t
  let W := Lanes.expI (sub (half (mul (A j) (mul t t))) (mul (H j) (Lanes.logI (den w t))))
  ⟨castI t,castI (gi t),castI W,castI (add (A j) (mul (H j) U)),
    castI (mul (mul (H j) U) (sub one U))⟩

theorem field_mem (j : ℕ) (w : ℚ) {t : Interval} {v : ℝ}
    (ht : inside t v) (hd : 0 < (den w t).lo) :
    Theory05.Fixed.full (field j w t) (general_hAt j) (w:ℝ) v := by
  obtain ⟨hh,ha⟩ := ha_mem j
  have hy : inside (mul t t) (v^2) := by rw [pow_two]; exact mul_mem ht ht
  have hg : inside (gi t) (Theory05.gauss v) := by
    unfold gi Theory05.gauss
    rw [neg_div]
    exact Lanes.expI_mem (neg_mem (half_mem hy))
  have hw := mul_mem (ri_mem w) hg
  have he := add_mem one_mem hw
  have hu := divide_mem hw he hd
  have hf := Lanes.expI_mem (sub_mem (half_mem (mul_mem ha hy)) (mul_mem hh (Lanes.logI_mem he hd)))
  exact ⟨⟨cast_mem ht,cast_mem hf,cast_mem hg⟩,
    cast_mem (add_mem ha (mul_mem hh hu)),cast_mem (mul_mem (mul_mem hh hu) (sub_mem one_mem hu))⟩

structure Key where
  b : ℚ
  w : ℚ
  a : ℚ
  B : ℚ
  l : ℚ

def Key.bare (k : Key) : Theory05.Params := ⟨k.l,k.b,k.a,k.B,0⟩
def param (k : Key) (j : ℕ) : Theory05.Params := {k.bare with rho := general_gridStep j k.bare}
def D0 (k : Key) := add (add one (posI (ri k.a))) (mul (rat 74 100) (posI (ri k.B)))
def cutDen (k : Key) := mul (ri k.l) (sub one (ri k.b))
def rhoDen (k : Key) := mul (mul (ri k.l) (ri k.b)) (sub one (ri k.b))
def spanI (k : Key) := mul (point 128) (root (divide (D0 k) (cutDen k)))
def count (k : Key) := ⌈((spanI k).hi:ℝ)/(S:ℝ)⌉₊
def active (k : Key) (j : ℕ) := (0:ℝ) < (k.b:ℝ) ∧ 0 < j
open Classical in
def rhoI (k : Key) (j : ℕ) := if active k j then
    divInt (root (divide (D0 k) (rhoDen k))) 112 else point 0
def coeff (k : Key) (j : ℕ) : Theory05.Fixed.Coeff :=
  ⟨castI (if j = 0 then cutDen k else ri k.l),castI (ri k.b),castI (ri k.a),
    castI (ri k.B),castI (rhoI k j)⟩

theorem d_mem (k : Key) : inside (D0 k) (Theory05.D k.bare) := by
  have h : inside (rat 74 100) ((74:ℝ)/100) := by
    simpa using rat_mem 74 (by decide : (0:ℤ)<100)
  exact add_mem (add_mem one_mem (pos_mem (ri_mem k.a))) (mul_mem h (pos_mem (ri_mem k.B)))

theorem span_bound (k : Key) (j : ℕ) (hd : 0 < (cutDen k).lo)
    (hr : 0 ≤ (divide (D0 k) (cutDen k)).lo) :
    128*√(Theory05.D (param k j) / ((param k j).lam*(1-(param k j).b))) ≤ (count k:ℝ) := by
  have h := root_mem (divide_mem (d_mem k) (mul_mem (ri_mem k.l) (sub_mem one_mem (ri_mem k.b))) hd) hr
  have h128 : inside (point 128) (128:ℝ) := by simpa using point_mem 128
  exact (ends (mul_mem h128 h)).2.trans (Nat.le_ceil _)

theorem coeff_mem (k : Key) (j : ℕ) (hd : active k j → 0 < (rhoDen k).lo)
    (hr : active k j → 0 ≤ (divide (D0 k) (rhoDen k)).lo) :
    Theory05.Fixed.compatible (coeff k j) (general_used j (param k j)) := by
  have h0 : inside (point 0) (0:ℝ) := by simpa using point_mem 0
  have hρ : inside (rhoI k j) (general_gridStep j k.bare) := by
    by_cases h : active k j
    · rw [rhoI,ite_eq_left h,general_gridStep,ite_eq_left (show 0<k.bare.b ∧ 0<j from h)]
      have hd' := mul_mem (mul_mem (ri_mem k.l) (ri_mem k.b)) (sub_mem one_mem (ri_mem k.b))
      have ht := divInt_mem (root_mem (divide_mem (d_mem k) hd' (hd h)) (hr h)) (by decide : (0:ℤ)<112)
      simpa only [Int.cast_ofNat,rhoDen,Key.bare] using ht
    · rw [rhoI,ite_eq_right h,general_gridStep,ite_eq_right (show ¬(0<k.bare.b ∧ 0<j) from h)]
      exact h0
  by_cases hj : j = 0
  · rw [general_used,ite_eq_left hj,coeff,ite_eq_left hj]
    exact ⟨cast_mem (mul_mem (ri_mem k.l) (sub_mem one_mem (ri_mem k.b))),
      cast_mem (ri_mem k.b),cast_mem (ri_mem k.a),cast_mem (ri_mem k.B),
      cast_mem (by rw [rhoI,ite_eq_right (show ¬active k j by simp [active,hj])]; exact h0)⟩
  · rw [general_used,ite_eq_right hj,coeff,ite_eq_right hj]
    exact ⟨cast_mem (ri_mem k.l),cast_mem (ri_mem k.b),cast_mem (ri_mem k.a),
      cast_mem (ri_mem k.B),cast_mem hρ⟩

def phiArg := mul (point 2) piGrid
def phiI := divide one (root phiArg)
def phiHi := (phiI.hi:ℝ) / (S:ℝ)
theorem phi_sound (h : 0 ≤ phiArg.lo) (hr : 0 < (root phiArg).lo) :
    Unified.Theory07.phiZero ≤ phiHi := by
  have h2 : inside (point 2) (2:ℝ) := by simpa using point_mem 2
  exact (ends (divide_mem one_mem (root_mem (mul_mem h2 piGrid_mem) h) hr)).2

