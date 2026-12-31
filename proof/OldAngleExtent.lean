import OldAngleField

noncomputable section
namespace L29Grid.OldAngleSemantic
open Real MeasureTheory Theory05.Universal
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- Historical Root/FloorRoot conditions copied literally at the common
224-bit scale. Their witness is supplied by old Evaluated (not recomputed). -/
def OldFloorRoot (n a : ℤ) : Prop := 0 ≤ a ∧ a*a ≤ n ∧ n < (a+1)*(a+1)
def OldRoot (a r : Interval) : Prop :=
  0 ≤ a.lo ∧ a.lo ≤ a.hi ∧
  OldFloorRoot (a.lo*S) r.lo ∧ OldFloorRoot (a.hi*S) (r.hi-1)

theorem old_root_mem {a r : Interval} {x : ℝ} (h : inside a x)
    (hr : OldRoot a r) : inside r (√x) := by
  have hp := scale_pos
  have hx : 0 ≤ x := (div_nonneg (by exact_mod_cast hr.1) hp.le).trans (ends h).1
  have h₁ : (r.lo:ℝ)^2 ≤ (a.lo:ℝ)*S := by
    rw [pow_two]
    exact_mod_cast hr.2.2.1.2.1
  have h₂' : a.hi*S < r.hi*r.hi := by
    have hh := hr.2.2.2.2.2
    simpa using hh
  have h₂ : (a.hi:ℝ)*S < (r.hi:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast h₂'
  have hv : (√x*S)^2 = x*S*S := by rw [mul_pow,sq_sqrt hx]; ring
  have hrpos : 0 ≤ r.hi := by have a := hr.2.2.2.1; omega
  rw [scaled] at h ⊢
  constructor
  · exact le_of_sq_le_sq (by rw [hv]; exact h₁.trans (mul_le_mul_of_nonneg_right h.1 hp.le))
      (by positivity)
  · exact le_of_sq_le_sq
      (by rw [hv]; exact (mul_le_mul_of_nonneg_right h.2 hp.le).trans h₂.le)
      (by exact_mod_cast hrpos)

/-- The old ceiling of 128 times the upper root really covers the interval.
It is used as the actual sample count, not a substitute recomputation. -/
theorem old_ceil_cover {r : Interval} {x : ℝ} {n : ℤ}
    (hr : inside r x) (hn : n = up (128*r.hi) S) (npos : 0 < n) :
    128*x ≤ (n.toNat:ℝ) := by
  have hS : 0 < S := by decide
  have h := Int.ediv_mul_le (-(128*r.hi)) hS.ne'
  have h' : 128*r.hi ≤ n*S := by
    rw [hn,up]
    linarith only [h]
  have hc : (128:ℝ)*(r.hi:ℝ) ≤ (n:ℝ)*S := by exact_mod_cast h'
  -- The two inequalities have the same S factor after clearing denominators.
  have hs : (128:ℝ)*x*S ≤ (128:ℝ)*(r.hi:ℝ) := by
    have hs' := (le_div_iff₀ scale_pos).mp (ends hr).2
    nlinarith only [hs']
  have hreal : 128*x ≤ (n:ℝ) := by
    by_contra! hh
    exact (not_lt_of_ge (hs.trans hc)) (mul_lt_mul_of_pos_right hh scale_pos)
  have hn' : ((n.toNat:ℕ):ℝ) = (n:ℝ) := by exact_mod_cast Int.toNat_of_nonneg npos.le
  simpa only [hn'] using hreal

/-- The old Guard's rational operands may use their common scaled denominator
rather than the later normalized Rat representation. Only their genuine
real enclosure is consumed here. -/
structure RawKey (k : L29Grid.Key) where
  b : Interval
  w : Interval
  a : Interval
  B : Interval
  l : Interval
  hb : inside b (k.b:ℝ)
  hw : inside w (k.w:ℝ)
  ha : inside a (k.a:ℝ)
  hB : inside B (k.B:ℝ)
  hl : inside l (k.l:ℝ)

namespace RawKey
variable {k : L29Grid.Key} (g : RawKey k)
def cap : Interval := add (add one (L29Grid.posI g.a))
  (mul (L29Grid.posI g.B) (rat 74 100))
def denom : Interval := mul g.l (sub one g.b)
def stepDen : Interval := mul (mul g.l g.b) (sub one g.b)

theorem cap_mem : inside g.cap (Theory05.D k.bare) := by
  have h : inside (rat 74 100) (74/100:ℝ) := by
    simpa using rat_mem 74 (by decide : (0:ℤ)<100)
  have hh := add_mem (add_mem one_mem (L29Grid.pos_mem g.ha))
    (mul_mem (L29Grid.pos_mem g.hB) h)
  unfold cap Theory05.D L29Grid.Key.bare
  rw [mul_comm (74/100:ℝ)]
  exact hh

theorem denom_mem : inside g.denom (k.bare.lam*(1-k.bare.b)) :=
  mul_mem g.hl (sub_mem one_mem g.hb)
theorem stepDen_mem : inside g.stepDen (k.bare.lam*k.bare.b*(1-k.bare.b)) :=
  mul_mem (mul_mem g.hl g.hb) (sub_mem one_mem g.hb)

end RawKey

structure Extent {k : L29Grid.Key} (g : RawKey k) (j : ℕ) where
  root : Interval
  count : ℤ
  rhoRoot : Interval
  denom_pos : 0 < g.denom.lo
  bound : OldRoot (divide g.cap g.denom) root
  count_eq : count = up (128*root.hi) S
  count_pos : 0 < count
  count_lt : count < 4096
  rho : L29Grid.active k j →
    0 < g.stepDen.lo ∧ OldRoot (divide g.cap g.stepDen) rhoRoot

theorem extent_cutoff {k : L29Grid.Key} {g : RawKey k} {j : ℕ}
    (e : Extent g j) (hl : 0 < k.bare.lam)
    (hb : 0 ≤ k.bare.b) (hb' : k.bare.b < 1) :
    Theory05.Cutoff (L29Grid.param k j) ((e.count.toNat:ℝ)/128) := by
  apply Theory05.Table.cutoff_of_count (p := L29Grid.param k j) (n := e.count.toNat) hl hb hb'
  have hm := old_root_mem (divide_mem g.cap_mem g.denom_mem e.denom_pos) e.bound
  exact old_ceil_cover hm e.count_eq e.count_pos

def oldRho {k : L29Grid.Key} {g : RawKey k} {j : ℕ} (e : Extent g j) : Interval :=
  if L29Grid.active k j then divInt e.rhoRoot 112 else point 0

def oldCoeff {k : L29Grid.Key} {g : RawKey k} {j : ℕ} (e : Extent g j) :
    Theory05.Fixed.Coeff :=
  ⟨L29Grid.castI (if j=0 then g.denom else g.l),
    L29Grid.castI g.b,L29Grid.castI g.a,L29Grid.castI g.B,L29Grid.castI (oldRho e)⟩

theorem old_coeff_sound {k : L29Grid.Key} {g : RawKey k} {j : ℕ} (e : Extent g j) :
    Theory05.Fixed.compatible (oldCoeff e) (general_used j (L29Grid.param k j)) := by
  have h0 : inside (point 0) (0:ℝ) := by simpa using point_mem 0
  have hρ : inside (oldRho e) (general_gridStep j k.bare) := by
    by_cases h : L29Grid.active k j
    · rw [oldRho,ite_eq_left h,general_gridStep,ite_eq_left (show 0<k.bare.b ∧ 0<j from h)]
      obtain ⟨hd,hr⟩ := e.rho h
      have ht := divInt_mem (old_root_mem (divide_mem g.cap_mem g.stepDen_mem hd) hr)
        (by decide : (0:ℤ)<112)
      simpa only [Int.cast_ofNat] using ht
    · rw [oldRho,ite_eq_right h,general_gridStep,ite_eq_right (show ¬(0<k.bare.b ∧ 0<j) from h)]
      exact h0
  by_cases hj : j = 0
  · rw [general_used,ite_eq_left hj,oldCoeff,ite_eq_left hj]
    exact ⟨L29Grid.cast_mem g.denom_mem,L29Grid.cast_mem g.hb,L29Grid.cast_mem g.ha,
      L29Grid.cast_mem g.hB,
      L29Grid.cast_mem (by rw [oldRho,ite_eq_right (show ¬L29Grid.active k j by simp [L29Grid.active,hj])]; exact h0)⟩
  · rw [general_used,ite_eq_right hj,oldCoeff,ite_eq_right hj]
    exact ⟨L29Grid.cast_mem g.hl,L29Grid.cast_mem g.hb,L29Grid.cast_mem g.ha,
      L29Grid.cast_mem g.hB,L29Grid.cast_mem hρ⟩

#print axioms old_root_mem
#print axioms old_ceil_cover
#print axioms extent_cutoff
#print axioms old_coeff_sound
end L29Grid.OldAngleSemantic
