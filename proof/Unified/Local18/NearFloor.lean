import Unified.Local18.WindowMartingale
import Unified.Local18.DyadicClock

/-! The near interval contains the target support for the near estimate.
The spatial normalizer below is an upper bound, independent of the step. -/
noncomputable section
open MeasureTheory Set SheTheorem
open scoped NNReal ENNReal

namespace Unified.Local18

def floorHeat := 2 * heatKernel 1 1
def nearLength (R : ℝ) := 1 + 9 * R
def nearPrice (R α j : ℝ) := nearLength R ^ (j-1) / floorHeat ^ α

theorem floorHeat_pos : 0 < floorHeat :=
  mul_pos zero_lt_two (heatKernel_pos zero_lt_one 1)

theorem nearLength_pos {R : ℝ} (hr : 4 ≤ R) : 0 < nearLength R := by
  unfold nearLength
  linarith

theorem nearLength_bound {a b R : ℝ} (hr : 4 ≤ R) (hab : b-a = 1) (n : ℕ) :
    volume.real (nearWindow a b R n) ≤ nearLength R := by
  have hp : 0 < R := by linarith
  have h (i) : R * Real.sqrt (stepTime i) ≤ R := mul_le_of_le_one_right hp.le
    (Real.sqrt_le_one.mpr (stepTime_le i))
  have p (i) := mul_nonneg hp.le (Real.sqrt_nonneg (stepTime i))
  rw [nearWindow, Real.volume_real_Ioo_of_le (by linarith [p n,p (n+1)]), nearLength]
  linarith [h n,h (n+1)]

theorem scaled_kernel_floor {t z : ℝ} (ht : 0 < t) (hz : |z| ≤ Real.sqrt t) :
    heatKernel 1 1 / Real.sqrt t ≤ heatKernel t z := by
  have h := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs,Real.sq_sqrt ht.le] at h
  have e : -(1:ℝ)^2 / (2*1) ≤ -z^2 / (2*t) := by
    rw [le_div_iff₀ (by positivity : 0 < 2*t)]
    linarith
  rw [heatKernel,ite_eq_left zero_lt_one,heatKernel,ite_eq_left ht,
    Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi) t,mul_inv_rev,div_eq_inv_mul,
    ← mul_assoc]
  rw [show 2 * Real.pi * 1 = 2 * Real.pi by ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) (by positivity)

theorem near_window {a b R t y : ℝ} {n : ℕ}
    (hp : 4 ≤ R) (ht : 0 < t) (hr : t ≤ stepTime n) (hy : y ∈ nearWindow a b R n) :
    floorHeat ≤ windowHeat (heatWindow a b R n) t y := by
  have h := Real.sqrt_pos.mpr ht
  have hr' := Real.sqrt_le_sqrt hr
  have j := mul_le_mul_of_nonneg_left (dyadic_sqrt n) (by linarith : 0 ≤ R)
  have k := mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (stepTime n))
  let S := Ioo (y-Real.sqrt t) (y+Real.sqrt t)
  have fit : S ⊆ heatWindow a b R n := fun _ hx =>
    ⟨by linarith [hy.1,hx.1],by linarith [hy.2,hx.2]⟩
  have i := integrable_heatKernel_sub ht y
  have len : y-Real.sqrt t ≤ y+Real.sqrt t := by linarith
  have : IsFiniteMeasure (volume.restrict S) := by unfold S; infer_instance
  calc
    _ = ∫ _x in S, heatKernel 1 1 / Real.sqrt t := by
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le len,floorHeat]
      field_simp
      ring
    _ ≤ ∫ x in S, heatKernel t (y-x) := by
      refine setIntegral_mono_on (integrable_const _) i.integrableOn measurableSet_Ioo ?_
      exact fun x hx => scaled_kernel_floor ht
        (abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩)
    _ ≤ _ := setIntegral_mono_set i.integrableOn
      (ae_of_all _ fun x => heatKernel_nonneg _ _) (ae_of_all _ fun _ hx => fit hx)

theorem near_price {L H v j : ℝ} (hl : 0 < L) (hh : 0 < H) (hv : 0 ≤ v) :
    H^(j-1) * (L*v/H)^j * (H/L) = L^(j-1) * v^j := by
  rw [Real.div_rpow (mul_nonneg hl.le hv) hh.le,Real.mul_rpow hl.le hv,
    Real.rpow_sub hh,Real.rpow_sub hl,Real.rpow_one,Real.rpow_one]
  have := Real.rpow_pos_of_pos hh j
  field_simp

theorem near_clock_point {a b R α j l t y H v : ℝ} {n : ℕ}
    (hp : 4 ≤ R) (ha : 0 ≤ α) (ht : 0 < t) (hr : t ≤ stepTime n)
    (hy : y ∈ nearWindow a b R n) (hh : 0 < H) (hv : 0 ≤ v) :
    Real.exp (-(l*H)) * H^(j-1) * (nearLength R * v / H)^j * (H / nearLength R) ≤
    nearPrice R α j * (Real.exp (-(l*H)) * windowHeat (heatWindow a b R n) t y ^ α * v^j) := by
  have hl := nearLength_pos hp
  have ph := floorHeat_pos
  have e := Real.rpow_le_rpow ph.le (near_window hp ht hr hy) ha
  have h : nearLength R ^ (j-1) ≤ nearPrice R α j * windowHeat (heatWindow a b R n) t y ^ α := by
    unfold nearPrice
    exact le_trans (div_mul_cancel₀ _ (Real.rpow_pos_of_pos ph α).ne').symm.le
      (mul_le_mul_of_nonneg_left e (by positivity))
  rw [mul_assoc (Real.exp _),mul_assoc (Real.exp _),near_price hl hh hv]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
    (Real.rpow_nonneg hv j)) (Real.exp_pos _).le).trans_eq (by ring)

end Unified.Local18
