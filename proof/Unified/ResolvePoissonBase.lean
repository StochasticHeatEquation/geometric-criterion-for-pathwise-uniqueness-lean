import Unified.BridgeAgreement
import Unified.PoissonUnit

/-! A one-slab bound for the normalized Poisson exponential. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable.Laplace

def jump (x : ℝ) := 1 - Real.exp (-x)
def psi (x : ℝ) := Real.exp (-x) - 1 + x

@[simp] theorem jump_zero : jump 0 = 0 := by simp [jump]
@[simp] theorem psi_zero : psi 0 = 0 := by simp [psi]
theorem jump_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ jump x :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
theorem jump_le (x : ℝ) : jump x ≤ 1 := sub_le_self _ (Real.exp_pos _).le

theorem jump_le_self (x : ℝ) : jump x ≤ x := by
  unfold jump
  linarith [Real.add_one_le_exp (-x)]

theorem remainder {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ Real.exp x * x^2 := by
  have h : Real.exp x - 1 ≤ Real.exp x * x := by
    have h' := mul_le_mul_of_nonneg_left (jump_le_self x) (Real.exp_pos x).le
    rw [jump,mul_sub,mul_one,← Real.exp_add, add_neg_cancel,Real.exp_zero] at h'
    exact h'
  nlinarith [mul_le_mul_of_nonneg_right h hx]

theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := by
  unfold psi
  linarith [Real.add_one_le_exp (-x)]

theorem psi_le_sq {x : ℝ} (hx : 0 ≤ x) : psi x ≤ x^2 := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add,neg_add_cancel, Real.exp_zero] at h
  have j := mul_le_mul_of_nonneg_right (jump_le_self x) hx
  unfold jump at j
  unfold psi
  nlinarith

theorem psi_cost {x : ℝ} (hx : 0 ≤ x) : ‖psi x‖ₑ ≤ cost x := by
  rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (psi_nonneg x),cost,
    ← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hx,← ENNReal.ofReal_pow hx]
  exact le_min (ENNReal.ofReal_le_ofReal (psi_le_sq hx))
    (ENNReal.ofReal_le_ofReal (by unfold psi; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]))

theorem one_atom {N : Measure Point} {A : Set Point} (hA : MeasurableSet A)
    (hu : ∀ᵐ p ∂N, 1 ≤ N {p}) (hn : N A = 1) :
    ∃ p, N.restrict A = Measure.dirac p := by
  have : NeZero (N.restrict A) := ⟨by
    intro h
    have hh := congrArg (fun M : Measure Point => M univ) h
    simp [hn] at hh⟩
  obtain ⟨p,hp,hp'⟩ := ((ae_restrict_mem hA).and (ae_restrict_of_ae hu)).exists
  have hs := singleton_subset_iff.mpr hp
  have he := le_antisymm ((measure_mono hs).trans hn.le) hp'
  have hz : N (A \ {p}) = 0 := by
    rw [measure_sdiff hs (measurableSet_singleton _).nullMeasurableSet (by simp [he]),hn,he,tsub_self]
  have hcon : A =ᵐ[N] ({p} : Set Point) := by
    filter_upwards [ae_iff.mpr (show N {x | ¬ x ∉ A \ {p}} = 0 by simp only [not_not]; exact hz)] with x hx
    exact ⟨fun h => by_contra fun hn => hx ⟨h,hn⟩, fun h => hs h⟩
  exact ⟨p, by rw [Measure.restrict_congr_set hcon,Measure.restrict_singleton,he,one_smul]⟩

theorem slab_estimate {N : Measure Point} {A : Set Point} (hA : MeasurableSet A)
    (hu : ∀ᵐ p ∂N, 1 ≤ N {p}) {n : ℕ} (hn : N A = n)
    {f : Point → ℝ} (hf : ∀ p, 0 ≤ f p) (hi : Integrable (fun p => jump (f p)) N)
    {w d M : ℝ} (hw : 0 ≤ w) (hd : w ≤ d) (hM : d ≤ M) :
    |Real.exp (-(∫ p in A, f p ∂N) + w) - 1 + (∫ p in A, jump (f p) ∂N) - w| ≤
      ((n : ℝ)^2 - n) + Real.exp M * d^2 + n*d := by
  let x := ∫ p in A, f p ∂N
  let y := ∫ p in A, jump (f p) ∂N
  have hx : 0 ≤ x := integral_nonneg hf
  have hy : 0 ≤ y := integral_nonneg (fun p => jump_nonneg (hf p))
  have hyn : y ≤ n := by
    have hh := setIntegral_mono_on hi.integrableOn (integrableOn_const
      (show N A ≠ ∞ by simp [hn])) hA (fun p _ => jump_le (f p))
    simpa [setIntegral_const,measureReal_def,hn] using hh
  have hz : n = 0 → x = 0 := by
    intro h
    simp [x,Measure.restrict_eq_zero.mpr (show N A = 0 by simp [hn,h])]
  have hj : jump x ≤ n := by
    by_cases h : n = 0
    · simp [hz h,h]
    exact (jump_le _).trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  have h0 : |Real.exp (-x) - 1 + y| ≤ (n : ℝ)^2 - n := by
    by_cases h : n ≤ 1
    · have he : y = jump x := by
        rcases Nat.eq_zero_or_pos n with h'|h'
        · rw [hz h',jump_zero]
          exact le_antisymm (by simpa [h'] using hyn) hy
        · have h1 : n = 1 := by omega
          obtain ⟨p,hp⟩ := one_atom hA hu (by simp [hn,h1])
          simp [x,y,hp]
      rw [he,jump]
      rcases Nat.eq_zero_or_pos n with h'|h'
      · simp [h',show Real.exp (-x) - 1 + (1 - Real.exp (-x)) = 0 by ring]
      · simp [show n = 1 by omega,show Real.exp (-x) - 1 + (1 - Real.exp (-x)) = 0 by ring]
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast Nat.lt_of_not_ge h
    have hn2 : (n : ℝ) ≤ (n:ℝ)^2 - n := by nlinarith
    unfold jump at hj
    exact abs_le.mpr ⟨by linarith,by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]⟩
  have h1 : |Real.exp (-x)*(Real.exp w - 1 - w)| ≤ Real.exp M * d^2 := by
    have hh : 0 ≤ Real.exp w - 1 - w := by linarith [Real.add_one_le_exp w]
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hh)]
    exact (mul_le_of_le_one_left hh (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))).trans
      ((remainder hw).trans (mul_le_mul (Real.exp_le_exp.mpr (hd.trans hM))
        (by nlinarith) (sq_nonneg _) (Real.exp_pos _).le))
  have h2 : |jump x*w| ≤ n*d := by
    rw [abs_of_nonneg (mul_nonneg (jump_nonneg hx) hw)]
    exact mul_le_mul hj hd hw (Nat.cast_nonneg _)
  change |Real.exp (-x+w) - 1 + y - w| ≤ _
  rw [Real.exp_add,show Real.exp (-x)*Real.exp w - 1 + y - w =
    (Real.exp (-x)-1+y) + Real.exp (-x)*(Real.exp w-1-w) - jump x*w by unfold jump; ring]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h0 h1)) h2)

end Unified.Stable.Laplace
