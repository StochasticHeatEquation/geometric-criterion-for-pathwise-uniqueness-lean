import Unified.Local17.TwoWeights

/-!
Off-box uniform decay in normalized-resolvent-bounds-proof, 25b7dffd.
The elementary majorant u ≤ t + u^4/t^3 yields twice the Jensen bound,
with the same exponent. This also works for a kernel with missing mass.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

noncomputable section
namespace Unified.Local17

variable {E : Type*} {Y Z : E → ℝ} {B C η r : ℝ}

private theorem quarter_pow {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (1/4 : ℝ)) ^ (4 : ℕ) = a := by
  simpa only [one_div, Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow ha (by decide : (4 : ℕ) ≠ 0)

private theorem quarter_bound {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    a ^ (1/4 : ℝ) ≤ t + a / t ^ 3 := by
  rcases le_total (a ^ (1/4 : ℝ)) t with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_left ht.le)
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h 3)
      (Real.rpow_nonneg ha _)).trans_eq (by rw [← pow_succ', quarter_pow ha])

theorem small_moment_bound [MeasurableSpace E] {P : Kernel E E} {f : E → ℝ}
    (sub : ∀ x, P x univ ≤ 1) (iy : ∀ x, Integrable Y (P x))
    (hy : ∀ x, 0 < Y x) (hz : ∀ x, 0 ≤ Z x)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ mainWeight Y Z y)
    (x : E) {A : ℝ} (ha : 0 < A) (he : act P Y x ≤ A) :
    act P f x ≤ 2 * A ^ (1/4 : ℝ) := by
  let t := A ^ (1/4 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos ha _
  have ip := (subprob_const sub x).1.const_mul t
  have iq := (iy x).div_const (t^3)
  have hu (y) : f y ≤ t * 1 + Y y / t ^ 3 := by
    rw [mul_one]
    exact (hf y).2.trans ((weight_le hy hz _ _ y).trans (quarter_bound (hy y).le ht))
  calc
    _ ≤ ∫ y, t * 1 + Y y / t ^ 3 ∂P x :=
      integral_mono_of_nonneg (ae_of_all _ fun y => (hf y).1)
        (ip.add iq) (ae_of_all _ hu)
    _ = t * act P (fun _ => 1) x + act P Y x / t ^ 3 := by
      rw [integral_add ip iq, integral_const_mul, integral_div]
      rfl
    _ ≤ t * 1 + A / t ^ 3 := add_le_add
      (mul_le_mul_of_nonneg_left (subprob_const sub x).2 ht.le)
      (div_le_div_of_nonneg_right he (by positivity))
    _ = _ := by
      have e : A / t ^ 3 = t := (div_eq_iff (by positivity : t ^ 3 ≠ 0)).mpr
        (by rw [← pow_succ']; exact (quarter_pow ha.le).symm)
      rw [e, mul_one, two_mul]

/-- A uniform upper bound depending on Z and an upper bound A for Y. -/
def smallZ (C η r A z : ℝ) :=
  z + r⁻¹ * (2 * (C * z ^ (1-η) * A ^ η) ^ (1/4 : ℝ))

theorem smallZ_zero (C r A : ℝ) (he : η < 1) :
    Tendsto (fun L : ℝ => smallZ C η r A L⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).rpow_const_nhds_zero (sub_pos.mpr he)
  have s : Tendsto (fun L : ℝ => C * L⁻¹ ^ (1-η) * A ^ η) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (h.const_mul C).mul_const (A ^ η)
  have d := s.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1/4)
  simpa only [smallZ, mul_zero, add_zero] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).add ((d.const_mul 2).const_mul r⁻¹)

theorem smallZ_mono (hc : 0 < C) (he : η ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    {y z L A : ℝ} (hy : 0 < y) (hz : 0 < z) (h1 : y ≤ A) (h2 : z ≤ L) :
    smallZ C η r y z ≤ smallZ C η r A L := by
  have hη := sub_pos.mpr he.2
  have hη' := he.1
  have hl := hz.trans_le h2
  have ha := hy.trans_le h1
  unfold smallZ
  gcongr

def RelativeDecay {ι : Type*} (Y Z : E → ℝ) (f : ι → E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ i x, x ∉ box Y Z L →
    f i x ≤ ε * mainWeight Y Z x

/-- Pick a single threshold A to handle both Y tails. Then the remaining
states have Y ≥ 1/A and Z < 1/L, so the denominator stays away from zero. -/
theorem relative_decay {ι : Type*} {f : ι → E → ℝ}
    (hy : ∀ x, 0 < Y x) (hz : ∀ x, 0 < Z x)
    (hb : 0 ≤ B) (hc : 0 < C) (he : η ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (tails : ∀ i x, f i x / mainWeight Y Z x ≤
      B * min (Y x ^ (1/8 : ℝ)) (Y x ^ (-(1/8) : ℝ)))
    (near : ∀ i x, f i x ≤ smallZ C η r (Y x) (Z x)) :
    RelativeDecay Y Z f := by
  intro ε hε
  have h0 : Tendsto (fun a : ℝ => B * a⁻¹ ^ (1/8 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).rpow_const_nhds_zero
        (by norm_num : (0 : ℝ) < 1/8)).const_mul B
  obtain ⟨A, a1, aε⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (h0.eventually (gt_mem_nhds hε))).exists
  have ap := zero_lt_one.trans_le a1
  let c := A⁻¹ ^ (1/4 : ℝ) / (1 + 1 : ℝ) ^ 8
  have cp : 0 < c := by unfold c; positivity
  have sm := (smallZ_zero C r A he.2).eventually (gt_mem_nhds (mul_pos hε cp))
  filter_upwards [eventually_ge_atTop A, sm] with L hL hsm
  intro i x hx
  have yp := hy x
  have zp := hz x
  have hv : 0 < mainWeight Y Z x := weight_pos hy (fun y => (hz y).le) _ _ x
  have useY (h : min (Y x ^ (1/8 : ℝ)) (Y x ^ (-(1/8) : ℝ)) ≤ A⁻¹ ^ (1/8 : ℝ)) :
      f i x ≤ ε * mainWeight Y Z x := (div_le_iff₀ hv).mp
    ((tails i x).trans ((mul_le_mul_of_nonneg_left h hb).trans aε.le))
  rcases le_total (Y x) A⁻¹ with l|l
  · exact useY ((min_le_left _ _).trans (Real.rpow_le_rpow yp.le l (by norm_num)))
  rcases le_total A (Y x) with u|u
  · apply useY
    apply (min_le_right _ _).trans
    rw [Real.rpow_neg yp.le, ← Real.inv_rpow yp.le]
    exact Real.rpow_le_rpow (by positivity) (inv_anti₀ ap u) (by norm_num)
  have zL : Z x < L⁻¹ := lt_of_not_ge (fun e => hx ⟨u.trans hL, e⟩)
  have z1 := zL.le.trans (inv_le_one_of_one_le₀ (a1.trans hL))
  have low : c ≤ mainWeight Y Z x := by
    unfold c mainWeight weight
    gcongr
  exact (near i x).trans ((smallZ_mono hc he hr yp zp u zL.le).trans
    (hsm.le.trans (mul_le_mul_of_nonneg_left low hε.le)))

end Unified.Local17
