import OldAngleGuard

/-! Convert precisely the old Allowed inequality and common denominator to
the real parameter conditions and the interval key consumed by Extent. -/
noncomputable section
namespace L29Grid.OldAngleSemantic.GuardBridge
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {x : Entry} {g : Family}

private theorem clear_guard (q b a B u d : ℝ) (hq : 0 < q) (hb : b < q)
    (hd : 0 < d)
    (hh : (100*q+100*max a 0+74*max B 0)*d ≤ 400*112^2*(q-b)*u) :
    (1+max (a/q) 0+(74/100)*max (B/q) 0)/(4*112^2*(1-b/q)) ≤ u/d := by
  have h : 0 < 1-b/q := sub_pos.mpr ((div_lt_iff₀ hq).mpr (by simpa using hb))
  have ma (v : ℝ) : max (v/q) 0 = max v 0/q := by
    simpa only [zero_div] using max_div_div_right hq.le v 0
  rw [ma,ma,div_le_div_iff₀ (by positivity) hd]
  apply le_of_mul_le_mul_right _ (show 0 < 100*q by positivity)
  calc
    _ = (100*q+100*max a 0+74*max B 0)*d := by field_simp
    _ ≤ 400*112^2*(q-b)*u := hh
    _ = _ := by field_simp; ring

structure RealGuard (x : Entry) (g : Family) : Prop where
  w : -1 < ((key g).w:ℝ)
  l : 0 < (key g).bare.lam
  b : 0 ≤ (key g).bare.b
  b' : (key g).bare.b < 1
  eps : 0 ≤ (epsilon x:ℝ)
  guard : L29Grid.active (key g) x.out.j →
    Theory05.D (key g).bare / (4*112^2*(1-(key g).bare.b)) ≤ (epsilon x:ℝ)

theorem real_guard (ha : Allowed x g) : RealGuard x g := by
  have act := active_iff ha
  obtain ⟨_,hq,hb,hb',hw,hl,he,hh⟩ := ha
  have hq' : (0:ℝ) < g.q := by exact_mod_cast hq
  have hb'' : (g.b:ℝ) < g.q := by exact_mod_cast hb'
  have he' : (0:ℝ) < x.ed := by exact_mod_cast he
  constructor
  all_goals simp only [L29Grid.Key.bare,key,epsilon,Theory05.D,Rat.cast_div,
    Rat.cast_intCast,Rat.cast_natCast]
  · rw [lt_div_iff₀ hq',neg_one_mul]
    exact_mod_cast hw
  · exact div_pos (by exact_mod_cast hl) hq'
  · exact div_nonneg (by exact_mod_cast hb) hq'.le
  · rw [div_lt_iff₀ hq',one_mul]
    exact hb''
  · exact div_nonneg (by positivity) he'.le
  · intro active
    apply clear_guard _ _ _ _ _ _ hq' hb'' he'
    have hz := hh (act.mp active)
    push_cast at hz
    exact_mod_cast hz

/-- Use the unreduced guard as supplied by the legacy evaluator. -/
def asRaw (x : Entry) (g : Family) (h : Fractions x g) : RawKey (key g) where
  b := rat (guardOf x g).b (guardOf x g).q
  w := rat (guardOf x g).w (guardOf x g).q
  a := rat (guardOf x g).a (guardOf x g).q
  B := rat (guardOf x g).b0 (guardOf x g).q
  l := rat (guardOf x g).lam (guardOf x g).q
  hb := h.b ▸ rat_mem _ h.pos
  hw := h.w ▸ rat_mem _ h.pos
  ha := h.a ▸ rat_mem _ h.pos
  hB := h.B ▸ rat_mem _ h.pos
  hl := h.l ▸ rat_mem _ h.pos

theorem guard_w_interval (h : Fractions x g) :
    rat (guardOf x g).w (guardOf x g).q = L29Grid.ri (key g).w :=
  rat_eq_ri h.pos h.w

theorem raw_intervals (h : Fractions x g) :
    (asRaw x g h).b = L29Grid.ri (key g).b ∧
    (asRaw x g h).w = L29Grid.ri (key g).w ∧
    (asRaw x g h).a = L29Grid.ri (key g).a ∧
    (asRaw x g h).B = L29Grid.ri (key g).B ∧
    (asRaw x g h).l = L29Grid.ri (key g).l ∧
    rat (guardOf x g).n (guardOf x g).q = L29Grid.ri ((x.out.n:ℚ)/x.out.nd) ∧
    rat (guardOf x g).eps (guardOf x g).q = L29Grid.ri (epsilon x) := by
  exact ⟨rat_eq_ri h.pos h.b,guard_w_interval h,rat_eq_ri h.pos h.a,rat_eq_ri h.pos h.B,
    rat_eq_ri h.pos h.l,rat_eq_ri h.pos (by simpa [L29Grid.N] using h.n),rat_eq_ri h.pos h.eps⟩

end L29Grid.OldAngleSemantic.GuardBridge
