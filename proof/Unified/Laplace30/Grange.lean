import Unified.Laplace30.CoarseStop
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Integrating factor for the stopped expectations of the ordinary
exponential test. No stochastic integrating-factor rule is used. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

theorem reverse_gronwall {a b : ℝ} (hab : a ≤ b) {A : ℝ} {B q g m : ℝ → ℝ}
    (cB : ContDiffOn ℝ 1 B (Icc a b))
    (dB : ∀ t ∈ Icc a b, HasDerivAt B (q t) t)
    (ig : IntegrableOn g (Ioc a b))
    (ident : ∀ t ∈ Icc a b, m t = A + ∫ s in Ioc t b, g s)
    (cost : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b), -q t * m t ≤ g t) :
    A ≤ exp (B b - B a) * m a := by
  have int := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ig
  have ca : AbsolutelyContinuousOnInterval (fun _ : ℝ => A) a b :=
    ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
  have hm : AbsolutelyContinuousOnInterval m a b := by
    apply (ca.sub (int.absolutelyContinuousOnInterval_intervalIntegral
      (c := b) (by simp))).congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    change A - (∫ s in b..t, g s) = _
    rw [ident t ht,intervalIntegral.integral_symm,intervalIntegral.integral_of_le ht.2]
    ring
  let w := fun s => exp (B b - B s)
  have hw : AbsolutelyContinuousOnInterval w a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hab]
    exact (contDiffOn_const.sub cB).exp
  have hd : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc a b), deriv m t = -g t := by
    filter_upwards [ae_restrict_of_ae int.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ b by
        simp [ae_iff])] with t h ht htb
    have h' := h (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self ht) b (by simp)
    have hder : HasDerivAt m (0 - g t) t := by
      apply ((hasDerivAt_const t A).sub h').congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht.1 (lt_of_le_of_ne ht.2 htb)] with s hs
      rw [ident s (Ioo_subset_Icc_self hs)]
      change _ = A - ∫ t in b..s, g t
      rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hs.2.le]
      ring
    simpa using hder.deriv
  have eq := hw.integral_deriv_mul_eq_sub hm
  rw [intervalIntegral.integral_of_le hab] at eq
  have hb : m b = A := by simp [ident b ⟨hab,le_rfl⟩]
  have he : w b = 1 := by simp [w]
  rw [hb,he,one_mul] at eq
  apply sub_nonpos.mp
  rw [←eq]
  apply integral_nonpos_of_ae
  filter_upwards [cost,hd,ae_restrict_mem measurableSet_Ioc] with t ht hh ht'
  have hw' : deriv w t = exp (B b - B t) * (0 - q t) :=
    ((hasDerivAt_const t (B b)).sub (dB t (Ioc_subset_Icc_self ht'))).exp.deriv
  rw [hh,hw',Pi.zero_apply]
  unfold w
  nlinarith [mul_le_mul_of_nonneg_left ht (exp_pos (B b - B t)).le]

end Unified.Laplace30.Coarse
