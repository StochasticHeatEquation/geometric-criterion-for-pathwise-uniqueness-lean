import Unified.Local19.RealMajorant

/-! The two real kernel inequalities of cert-kernel (25b7dffd),
including absolute integrability for use in the amplitude estimates. -/

noncomputable section
open Real MeasureTheory

namespace Unified.Local19

variable {x β : ℝ}

theorem kernel0_cont (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval) :
    ContinuousOn (kernel0 x β) (Set.Ioi 0) := by
  have h := safe_x hx hy (Metric.mem_ball_self (by norm_num))
  refine (Complex.continuous_re.comp_continuousOn h.cont).congr ?_
  intro s hs
  simp only [Function.comp_apply, paramK_real hx hy hs, Complex.ofReal_re]

theorem cert_kernel_mass (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval) :
    IntegrableOn (fun s => |kernel0 x β s|) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0:ℝ), |kernel0 x β s|) < 1 := by
  have hi : IntegrableOn (fun s => (2/3) * realDecay s) (Set.Ioi 0) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi (by norm_num : (-1000/817:ℝ) < 0) 0) _
  have hj : IntegrableOn (fun s => realBound s - (2/3) * realDecay s) (Set.Ioi 0) :=
    Integrable.sub realBound_mass.1 hi
  have h : ∀ᵐ s ∂volume.restrict (Set.Ioi (0:ℝ)),
      |kernel0 x β s| ≤ realBound s - (2/3) * realDecay s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using real_majorant hx hy hs
  have hk : IntegrableOn (fun s => |kernel0 x β s|) (Set.Ioi 0) := by
    refine Integrable.mono' hj ((kernel0_cont hx hy).abs.aestronglyMeasurable measurableSet_Ioi) ?_
    simpa only [Real.norm_eq_abs, abs_abs] using h
  refine ⟨hk, (integral_mono_ae hk hj h).trans_lt ?_⟩
  rw [integral_sub realBound_mass.1 hi, realBound_mass.2, integral_const_mul]
  unfold realDecay
  rw [integral_exp_mul_Ioi (by norm_num : (-1000/817:ℝ) < 0)]
  norm_num

theorem cert_kernel_weighted (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval) :
    IntegrableOn (fun s => exp s * |kernel0 x β s|) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0:ℝ), exp s * |kernel0 x β s|) < 6 := by
  have hi : IntegrableOn (fun s => (1/3) * exp ((-183/817)*s)) (Set.Ioi 0) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi (by norm_num : (-183/817:ℝ) < 0) 0) _
  have hj : IntegrableOn (fun s => realBound s + (1/3) * exp ((-183/817)*s)) (Set.Ioi 0) :=
    Integrable.add realBound_mass.1 hi
  have h : ∀ᵐ s ∂volume.restrict (Set.Ioi (0:ℝ)),
      exp s * |kernel0 x β s| ≤ realBound s + (1/3) * exp ((-183/817)*s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using weighted_majorant hx hy hs
  have hk : IntegrableOn (fun s => exp s * |kernel0 x β s|) (Set.Ioi 0) := by
    refine Integrable.mono' hj ((continuous_exp.continuousOn.mul
      (kernel0_cont hx hy).abs).aestronglyMeasurable measurableSet_Ioi) ?_
    simpa only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (exp_pos _)] using h
  refine ⟨hk, (integral_mono_ae hk hj h).trans_lt ?_⟩
  rw [integral_add realBound_mass.1 hi, realBound_mass.2, integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : (-183/817:ℝ) < 0)]
  norm_num

end Unified.Local19
