import Unified.Local16.SharpPsi
import Unified.Local16.FractionIntegral

/-! Recover the fractional loss by adding back the tangent at one.
The two positive integrals are finite before cancellation. -/
open MeasureTheory Set Filter Real Unified.Stable Unified.Stable.Laplace
open scoped ENNReal
noncomputable section
namespace Unified.Local16

variable {q z : ℝ}

def lossKernel (q z c : ℝ) := fracWt q c * ENNReal.ofReal (exp (-c)) * ENNReal.ofReal (psi (c*z))

theorem loss_mix (hq : 0 < q) (hq' : q < 1) (hz : 0 < z) :
    (∫⁻ c in Ioi (0:ℝ), lossKernel q z c) =
      ENNReal.ofReal (fracNorm q) * ENNReal.ofReal (fracLoss q z) := by
  let U := fun (x c : ℝ) => fracWt q c * ENNReal.ofReal (1 - exp (-(c*x)))
  let V := fun c : ℝ => ENNReal.ofReal z * ENNReal.ofReal (c^(-q) * exp (-c))
  have hU (x) : Measurable (U x) := by unfold U fracWt; fun_prop
  have hp : 0 < 1+z := by positivity
  have he (c : ℝ) (hc : 0 < c) : lossKernel q z c + U (1+z) c = U 1 c + V c := by
    have h₁ : 0 ≤ 1 - exp (-(c*(1+z))) :=
      sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hc hp).le))
    have h₂ : 0 ≤ 1 - exp (-(c*1)) :=
      sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    unfold lossKernel U V fracWt
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hz.le,← ENNReal.ofReal_add
        (mul_nonneg (by positivity) (psi_nonneg _)) (mul_nonneg (by positivity) h₁),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) h₂) (by positivity)]
    unfold psi
    rw [show -(c*(1+z)) = -c + -(c*z) by ring,exp_add,mul_one]
    congr 1
    field_simp
    ring
  have hV : (∫⁻ c in Ioi (0:ℝ), V c) = ENNReal.ofReal z * ENNReal.ofReal (Gamma (1-q)) := by
    unfold V
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h := gamma_mix (sub_pos.mpr hq') zero_lt_one
    simpa only [show 1-q-1 = -q by ring,mul_one,Real.one_rpow] using
      congrArg (ENNReal.ofReal z * ·) h
  have hi (x : ℝ) (hx : 0 ≤ x) : (∫⁻ c in Ioi (0:ℝ), U x c) =
      ENNReal.ofReal (fracNorm q) * ENNReal.ofReal (x^q) := fraction_integral hq hq' hx
  have hf : (∫⁻ c in Ioi (0:ℝ), U (1+z) c) ≠ ∞ := by
    rw [hi _ hp.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  apply (ENNReal.add_left_inj hf).mp
  rw [← lintegral_add_right _ (hU _)]
  refine (lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono he)).trans ?_
  rw [lintegral_add_left (hU _),hi _ zero_le_one,hV,hi _ hp.le,Real.one_rpow,
    ENNReal.ofReal_one,mul_one,← mul_add,← ENNReal.ofReal_add (fracLoss_nonneg hq hq' hz)
      (Real.rpow_nonneg hp.le _),← ENNReal.ofReal_mul hz.le,
    ← ENNReal.ofReal_add (fracNorm_pos hq hq').le
      (mul_pos hz (Gamma_pos_of_pos (sub_pos.mpr hq'))).le,
    ← ENNReal.ofReal_mul (fracNorm_pos hq hq').le]
  unfold fracNorm fracLoss
  congr 1
  field_simp
  ring

end Unified.Local16
