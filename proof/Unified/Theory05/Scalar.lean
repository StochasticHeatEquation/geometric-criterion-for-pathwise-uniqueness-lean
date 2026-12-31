import Unified.Theory05.Tail
import Unified.Theory05.Fixed

noncomputable section
namespace Theory05
open Real MeasureTheory
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def hAt (i : Fin 2426) := 1/(1+((keyAtIndex i).1:ℝ)/1000)

theorem exponent_eq (i : Fin 2426) (hj : 0 < (keyAtIndex i).1) :
    exponent (keyAtIndex i).1 = 1/(1-hAt i) := by
  let j := ((keyAtIndex i).1:ℝ)
  have hj' : 0 < j := by unfold j; exact_mod_cast hj
  unfold exponent hAt
  push_cast
  change (1000+j)/j = 1/(1-1/(1+j/1000))
  have hn : 0 < 1-1/(1+j/1000) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  rw [div_eq_div_iff hj'.ne' hn.ne']
  field_simp
  ring

theorem factor_eq {w : ℝ} (hw : -1 < w) (h t : ℝ) :
    factor h w t = gauss t ^ (1-2*h) * (1+w*gauss t)^(-h) := by
  rw [Real.rpow_def_of_pos (show 0 < gauss t from exp_pos _),
    Real.rpow_def_of_pos (denom_pos hw t), ← exp_add]
  unfold factor
  rw [show log (gauss t) = -t^2/2 from log_exp _]
  congr 1
  ring

def normValue (f : ℝ → ℝ) (j : ℕ) (φ : ℝ) :=
  (φ * ∫ t, (max 0 (f t)) ^ exponent j) ^ (exponent j)⁻¹

def scalar (j : ℕ) (A N φhi : ℝ) (S : ℕ) :=
  if S = 0 then A ≤ N else
    A^(1000+j) * (φhi*S/2^53)^j ≤ N^(1000+j)

theorem scalar_bound {j S : ℕ} {A N φ φhi : ℝ} (f : ℝ → ℝ)
    (hj : 0 < j) (ha : 0 < A) (hn : 0 < N) (hp : 0 ≤ φ) (hh : φ ≤ φhi)
    (ht : scalar j A N φhi S)
    (hi : (∫ t, density f j A t) ≤ (S:ℝ)/2^53) :
    normValue f j φ ≤ N := by
  have hq : 0 < exponent j := zero_lt_one.trans_le (exponent_ge hj)
  have hi0 : 0 ≤ ∫ t, density f j A t :=
    integral_nonneg fun t => Real.rpow_nonneg (div_nonneg (le_max_left ..) ha.le) _
  have h0 : 0 ≤ φhi := hp.trans hh
  have hsc : A^(1000+j) * (φhi*S/2^53)^j ≤ N^(1000+j) := by
    by_cases hS : S = 0
    · simp [hS,zero_pow hj.ne',pow_nonneg hn.le]
    · simpa [scalar,hS] using ht
  have he : (∫ t, (max 0 (f t)) ^ exponent j) =
      A ^ exponent j * ∫ t, density f j A t := by
    rw [← integral_const_mul]
    congr 1
    funext t
    unfold density
    rw [← Real.mul_rpow ha.le (div_nonneg (le_max_left ..) ha.le), mul_div_cancel₀ _ ha.ne']
  unfold normValue
  rw [he, Real.rpow_inv_le_iff_of_pos
    (mul_nonneg hp (mul_nonneg (Real.rpow_nonneg ha.le _) hi0)) hn.le hq]
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ exponent j)^j = x^(1000+j) := by
    rw [← Real.rpow_mul_natCast hx, exponent, div_mul_cancel₀ _ (by positivity : (j:ℝ) ≠ 0),
      Real.rpow_natCast]
  rw [mul_left_comm]
  apply le_of_pow_le_pow_left₀ hj.ne' (Real.rpow_nonneg hn.le _)
  rw [mul_pow,hpow _ ha.le,hpow _ hn.le]
  refine le_trans ?_ hsc
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha.le _)
  apply pow_le_pow_left₀ (mul_nonneg hp hi0) _ j
  rw [mul_div_assoc]
  exact mul_le_mul hh hi hi0 h0

/-- Two uncorrected interval triples, with the second enclosing the derivative
on the entire neighborhood. The corrected pair is computed by integer arithmetic. -/
def Inputs (p : Params) (h w : ℝ) (a : Sample) : Prop :=
  a.W = factor h w a.t ∧ a.g = gauss a.t ∧
  ∃ P Q, a.q = Fixed.pair P Q ∧ encloses P (L p (X a.t a.W a.g)) ∧
    ∀ t : ℝ, |t-a.t| ≤ 1/128 → encloses Q (L p (secondVector h w t))

theorem original_checks {p h w xs} (hw : -1 < w)
    (hc : ∀ a ∈ xs, Inputs p h w a) (s : ℤ) :
    Checks p s (target p h w s) (secondVector h w) xs := by
  apply checks_of_contact hw
  intro a ha
  obtain ⟨hW,hg,P,Q,hq,hP,hQ⟩ := hc a ha
  refine ⟨by unfold target; rw [hW,hg],by rw [hq]; exact hP,?_⟩
  intro t ht
  rw [hq]
  exact Fixed.pair_mem hP (hQ t ht)

theorem norm_of_table {p w x xs} (hw : -1 < w) (i : Fin 2426)
    (hj : 0 < (keyAtIndex i).1)
    (hc : ∀ a ∈ x::xs, Inputs p (hAt i) w a)
    (hm : mesh x xs) (hx : x.t = 0) (hr : Cutoff p (xs.getLastD x).t)
    (d m : ℕ) {s : ℤ} (hs : -(m:ℤ) ≤ s ∧ s ≤ m)
    {f : ℕ → ℕ} (hf : ∀ k ≤ 8192, meets (keyAtIndex i).1 k (f k))
    {N φ φhi : ℝ} (hn : 0 < N) (hp : 0 ≤ φ) (hh : φ ≤ φhi)
    (ht : let b := bits (peak d m ((x::xs).map Sample.q))
          scalar (keyAtIndex i).1 (unitAt d * 2^b) N φhi
            (reflected ((shifts m).map (total d b f (x::xs))))) :
    normValue (target p (hAt i) w s) (keyAtIndex i).1 φ ≤ N := by
  let b := bits (peak d m ((x::xs).map Sample.q))
  have ha : 0 < unitAt d * 2^b := mul_pos (unit_pos d) (by positivity)
  apply scalar_bound _ hj ha hn hp hh ht
  rw [split_integral hr hw _ _ hj]
  have h := integrated_pair (original_checks hw hc s) (original_checks hw hc (-s)) hm i hj d m hs hf
  dsimp only at h
  rw [hx] at h
  exact h

#print axioms norm_of_table
#print axioms factor_eq
#print axioms exponent_eq
end Theory05
