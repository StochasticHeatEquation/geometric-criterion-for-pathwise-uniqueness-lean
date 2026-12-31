import Unified.Local19.BernsteinTransform
import Unified.Local19.RealMoments

/- Use the real power from cert-data only on s > 0. The value at
   s = 0 is irrelevant to all the integrals and is never continued. -/
noncomputable section
open Real MeasureTheory
namespace SHEUnified.R1
open Unified.Local19

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def paperKernel (x β s : ℝ) : ℝ :=
  let d := (2-β)*x
  let q := 1-(d+β)
  (1-exp (-s/d))^(-q) - 1

def paperShift {N : ℕ} (c : Fin (N+1) → ℝ) (v s : ℝ) : ℝ :=
  ((1-v+v*exp s)⁻¹)^6 * bernsteinValue c (v*exp s / (1-v+v*exp s))

def paperTransform {N : ℕ} (c : Fin (N+1) → ℝ) (v x β : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0:ℝ), paperKernel x β s * paperShift c v s

theorem paper_kernel_eq {x β s : ℝ} (hx : x ∈ globalX.interval)
    (hb : β ∈ globalBeta.interval) (hs : 0 < s) :
    paperKernel x β s = kernel0 x β s := by
  let d := (2-β)*x
  have hx' : 1/3 ≤ x := hx.1
  have hb' : β ≤ 1/2 := hb.2
  have hd : 0 < d := mul_pos (by linarith) (by linarith)
  have hbase : 0 < 1 - exp (-s/d) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hd))
  change (1-exp (-s/d))^(-(1-(d+β))) - 1 =
    exp ((d+β-1) * log (1-exp (s * (-1/d)))) - 1
  rw [Real.rpow_def_of_pos hbase, show -s/d = s*(-1/d) by ring,
    show -(1-(d+β)) = d+β-1 by ring, mul_comm (Real.log _)]

theorem paper_kernel_moments {x β : ℝ} (hx : x ∈ globalX.interval)
    (hb : β ∈ globalBeta.interval) :
    IntegrableOn (fun s => |paperKernel x β s|) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0:ℝ), |paperKernel x β s|) < 1 ∧
    IntegrableOn (fun s => exp s * |paperKernel x β s|) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0:ℝ), exp s * |paperKernel x β s|) < 6 := by
  have h : Set.EqOn (fun s => |kernel0 x β s|) (fun s => |paperKernel x β s|)
      (Set.Ioi 0) := fun _ hs => congrArg abs (paper_kernel_eq hx hb hs).symm
  have hw : Set.EqOn (fun s => exp s * |kernel0 x β s|)
      (fun s => exp s * |paperKernel x β s|) (Set.Ioi 0) :=
    fun s hs => congrArg (exp s * ·) (h hs)
  obtain ⟨h₁, h₂⟩ := cert_kernel_mass hx hb
  obtain ⟨h₃, h₄⟩ := cert_kernel_weighted hx hb
  rw [setIntegral_congr_fun measurableSet_Ioi h] at h₂
  rw [setIntegral_congr_fun measurableSet_Ioi hw] at h₄
  exact ⟨h₁.congr_fun h measurableSet_Ioi, h₂, h₃.congr_fun hw measurableSet_Ioi, h₄⟩

theorem paper_transform_eq {N : ℕ} (c : Fin (N+1) → ℝ) {v x β : ℝ}
    (hv : v ∈ Set.Icc 0 1) (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval) :
    paperTransform c v x β = kernelIntegral (shiftedSum c v) x β := by
  unfold paperTransform kernelIntegral
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only [paperShift]
  rw [paper_kernel_eq hx hb hs, shiftedSum_eq hv c]

/-- The real integrand is absolutely integrable, even in degree zero
    and for either endpoint of the amplitude interval. -/
theorem paper_transform_integrable {N : ℕ} (c : Fin (N+1) → ℝ) {v x β M : ℝ}
    (hv : v ∈ Set.Icc 0 1) (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval)
    (hc : ∀ i, |c i| ≤ M) :
    IntegrableOn (fun s => paperKernel x β s * paperShift c v s) (Set.Ioi 0) ∧
    |paperTransform c v x β| ≤ M ∧ (0 < M → |paperTransform c v x β| < M) := by
  let F := fun s => kernel0 x β s * shiftedSum c v s
  let B := fun s => |kernel0 x β s| * M
  obtain ⟨hm, hmass⟩ := cert_kernel_mass hx hb
  have hi : IntegrableOn B (Set.Ioi 0) := Integrable.mul_const hm M
  have hd : ∀ᵐ s ∂volume.restrict (Set.Ioi (0:ℝ)), ‖F s‖ ≤ B s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    unfold F
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (shiftedSum_bound hv c hc s hs) (abs_nonneg _)
  have hf : ContinuousOn F (Set.Ioi 0) :=
    (kernel0_cont hx hb).mul (shiftedSum_cont hv c).continuousOn
  have hu : IntegrableOn F (Set.Ioi 0) :=
    Integrable.mono' hi (hf.aestronglyMeasurable measurableSet_Ioi) hd
  refine ⟨hu.congr_fun ?_ measurableSet_Ioi, ?_⟩
  · intro s hs
    dsimp only [F, paperShift]
    rw [paper_kernel_eq hx hb hs, shiftedSum_eq hv c]
  · have h := norm_integral_le_of_norm_le hi hd
    unfold B at h
    rw [Real.norm_eq_abs, integral_mul_const] at h
    rw [paper_transform_eq c hv hx hb]
    have hm' := (abs_nonneg _).trans (hc 0)
    exact ⟨h.trans (mul_le_of_le_one_left hm' hmass.le),
      fun hM => h.trans_lt (mul_lt_of_lt_one_left hM hmass)⟩

private theorem disc_on_same_interval {I : Set ℝ} {f g : ℝ → ℝ} {b A : ℝ}
    (hf : DiscBound I f b A) (he : Set.EqOn f g I) : DiscBound I g b A := by
  intro u hu
  obtain ⟨F, ha, hb, hr⟩ := hf u hu
  refine ⟨F, ha, hb, ?_⟩
  intro y hy hball
  rw [hr y hy hball, he hy]

/-- Separate analytic extensions on discs of radii 0.28 and 0.8.
    The Bernstein coefficients are fixed before either extension. -/
theorem paper_transform_discs {N : ℕ} (c : Fin (N+1) → ℝ) {v M : ℝ}
    (hv : v ∈ Set.Icc 0 1) (hc : ∀ i, |c i| ≤ M) :
    ParameterDiscs globalX globalBeta (paperTransform c v) (24*M) := by
  have h := cert_kernel_discs hv c ((abs_nonneg _).trans (hc 0)) hc
  refine ⟨?_, ?_⟩
  · intro β hb
    exact disc_on_same_interval (h.alongX β hb)
      (fun _ hx => (paper_transform_eq c hv hx hb).symm)
  · intro x hx
    exact disc_on_same_interval (h.alongY x hx)
      (fun _ hb => (paper_transform_eq c hv hx hb).symm)

/-- Identify the transform used in the table and amplitude computations. -/
theorem paper_transform19 (c : Fin 20 → ℝ) {v x β : ℝ}
    (hv : v ∈ Set.Icc 0 1) (hx : x ∈ globalX.interval) (hb : β ∈ globalBeta.interval) :
    paperTransform (N := 19) c v x β = polyTransform c x β v := by
  rw [paper_transform_eq (N := 19) c hv hx hb]
  have he : shiftedSum (N := 19) c v = (fun s => ∑ i, c i * shifted v i s) := by
    funext s
    exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (shifted_table v i s).symm
  rw [he]
  rfl

end SHEUnified.R1
end
