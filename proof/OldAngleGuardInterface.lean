import OldAngleGuardExtent

/-! A single structural statement for the scalar part of the old evaluated entry.
No new grid, rational pass, field approximation or cutoff witness is supplied. -/
noncomputable section
namespace L29Grid.OldAngleSemantic.GuardBridge
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed Theory05.Universal
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {x : Entry} {g : Family} {e : Data} {f : ℕ → ℕ}

theorem rat_scaled (a q s : ℤ) (hq : 0 < q) (hs : 0 < s) :
    rat (a*s) (q*s) = rat a q := by
  apply rat_congr (mul_pos hq hs) hq
  push_cast
  exact mul_div_mul_right _ _ (by positivity)

/-- This identity is independent of the algorithm that produced z. -/
theorem scaled_weight (h : Fractions x g) (z : Interval) :
    mul (rat (guardOf x g).w (guardOf x g).q) z =
      mul (L29Grid.ri (key g).w) z := by rw [guard_w_interval h]

theorem scaled_denominator (h : Fractions x g) (z : Interval) :
    add one (mul (rat (guardOf x g).w (guardOf x g).q) z) =
      add one (mul (L29Grid.ri (key g).w) z) := by rw [scaled_weight h]

theorem scaled_domain (h : Fractions x g) (z : Interval) :
    0 < (add one (mul (rat (guardOf x g).w (guardOf x g).q) z)).lo ↔
      0 < (add one (mul (L29Grid.ri (key g).w) z)).lo := by
  rw [scaled_denominator h]

private theorem same_rat {a q : ℤ} {r : ℚ} (h : (a:ℝ)/q = (r:ℝ)) :
    (a:ℚ)/q = r := by
  apply Rat.cast_injective (α := ℝ)
  simpa only [Rat.cast_div,Rat.cast_intCast] using h

theorem exact_key (h : Fractions x g) :
    let u := guardOf x g
    (⟨(u.b:ℚ)/u.q,(u.w:ℚ)/u.q,(u.a:ℚ)/u.q,(u.b0:ℚ)/u.q,
      (u.lam:ℚ)/u.q⟩ : L29Grid.Key) = key g ∧
    (u.n:ℚ)/u.q = (x.out.n:ℚ)/x.out.nd ∧ (u.eps:ℚ)/u.q = epsilon x := by
  dsimp only
  refine ⟨?_,same_rat (by simpa [L29Grid.N] using h.n),same_rat h.eps⟩
  rw [same_rat h.b,same_rat h.w,same_rat h.a,same_rat h.B,same_rat h.l]

/-- The exact four relevant projections of Allowed and the historical
scalar and operand checks. The bounds and powers refer to one count and f. -/
structure Fragment (x : Entry) (g : Family) (e : Data) (f : ℕ → ℕ) : Prop where
  allowed : Allowed x g
  scalar : Scalar x.out
  bounds : Bounds (guardOf x g) e
  least : 0 < x.out.j → ∀ i ≤ 8192, Least x.out.j i (f i)

structure Interface (x : Entry) (g : Family) (e : Data) (f : ℕ → ℕ) : Prop where
  scaled : Fractions x g
  admissible : RealGuard x g
  scalar : Theory05.Table.Scalar x.out
  n_pos : 0 < L29Grid.N x.out
  length : 0 < e.count.toNat ∧ e.count.toNat < 4096
  cutoff : Theory05.Cutoff (L29Grid.param (key g) x.out.j) ((e.count.toNat:ℝ)/128)
  range_eq : radius (guardOf x g) = general_radius x.out.j (L29Grid.param (key g) x.out.j)
  compatible : Theory05.Fixed.compatible (coeff (guardOf x g) e)
    (general_used x.out.j (L29Grid.param (key g) x.out.j))
  powers_ok : 0 < x.out.j → ∀ i ≤ 8192, Theory05.meets x.out.j i (f i)
  powers_eq : 0 < x.out.j → ∀ i ≤ 8192, f i = L29Grid.powers x.out.j i

theorem interface_of_fragment (h : Fragment x g e f) : Interface x g e f := by
  have ha := h.allowed
  have hs := h.scalar
  have hb := h.bounds
  refine ⟨fractions ha hs,real_guard ha,(scalar_iff _).mp hs,?_,?_,
    count_cutoff ha hs hb,radius_eq ha hs,coeff_compatible ha hs hb,
    powers_ok h.least,fun hj i hi => least_eq_power hi (h.least hj i hi)⟩
  · have hn := hs.2.1
    have hd := hs.2.2.1
    unfold L29Grid.N
    positivity
  · have hc := hb.2.2.2.1
    have hmax := hb.2.2.2.2.1
    omega

end L29Grid.OldAngleSemantic.GuardBridge
