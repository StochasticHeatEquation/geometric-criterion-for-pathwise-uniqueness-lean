import Unified.Local19.ParameterKernel
import Unified.Local19.TransformTable

/-! Arbitrary degree and fixed coefficients as in cert-kernel, 25b7dffd.
Both endpoints of the amplitude interval are allowed. -/

noncomputable section
open Real Finset

namespace Unified.Local19

def shiftH (v s : ℝ) := (1-v+v*exp s)⁻¹

def shiftedBasis (N : ℕ) (v : ℝ) (i : Fin (N+1)) (s : ℝ) :=
  let H := shiftH v s
  H ^ 6 * ((1-v)*H) ^ (N-i.val) * (v*exp s*H) ^ i.val * (N.choose i.val : ℝ)

def shiftedSum {N : ℕ} (c : Fin (N+1) → ℝ) (v s : ℝ) :=
  ∑ i, c i * shiftedBasis N v i s

variable {N : ℕ} {v M : ℝ}

def bernsteinValue (c : Fin (N+1) → ℝ) (u : ℝ) :=
  ∑ i, c i * ((N.choose i.val : ℝ) * u ^ i.val * (1-u) ^ (N-i.val))

/-- The real shift in cert-data, including its prefactor. -/
theorem shiftedSum_eq (hv : v ∈ Set.Icc 0 1) (c : Fin (N+1) → ℝ) (s : ℝ) :
    shiftedSum c v s = ((1-v+v*exp s)⁻¹)^6 *
      bernsteinValue c (v * exp s / (1-v+v*exp s)) := by
  have h : 1 - v * exp s * shiftH v s = (1-v)*shiftH v s := by
    have he : (1-v+v*exp s)*shiftH v s = 1 :=
      mul_inv_cancel₀ (shift_mass_pos hv s).ne'
    rw [add_mul] at he
    linarith
  rw [div_eq_mul_inv]
  change shiftedSum c v s = shiftH v s ^ 6 * bernsteinValue c (v * exp s * shiftH v s)
  unfold shiftedSum bernsteinValue
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [shiftedBasis]
  rw [h]
  ring

theorem shiftedBasis_nonneg (hv : v ∈ Set.Icc 0 1) (i : Fin (N+1)) (s : ℝ) :
    0 ≤ shiftedBasis N v i s := by
  have hh : 0 < shiftH v s := inv_pos.mpr (shift_mass_pos hv s)
  have h1 := sub_nonneg.mpr hv.2
  have h0 := hv.1
  unfold shiftedBasis
  dsimp only
  positivity

theorem shifted_partition (hv : v ∈ Set.Icc 0 1) (N : ℕ) (s : ℝ) :
    ∑ i, shiftedBasis N v i s = shiftH v s ^ 6 := by
  let H := shiftH v s
  let a := (1-v)*H
  let b := v*exp s*H
  have he : b+a=1 := by
    unfold a b H shiftH
    rw [← add_mul, add_comm, mul_inv_cancel₀ (shift_mass_pos hv s).ne']
  calc
    _ = H ^ 6 * ∑ i : Fin (N+1), b ^ i.val * a ^ (N-i.val) * (N.choose i.val : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [shiftedBasis, a, b, H]
      ring
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => b ^ i * a ^ (N-i) * (N.choose i : ℝ)),
        ← add_pow, he, one_pow, mul_one]

theorem shiftedSum_bound (hv : v ∈ Set.Icc 0 1) (c : Fin (N+1) → ℝ)
    (hc : ∀ i, |c i| ≤ M) (s : ℝ) (hs : 0 < s) : |shiftedSum c v s| ≤ M := by
  have hm := (abs_nonneg _).trans (hc 0)
  have hu : 1 ≤ 1-v+v*exp s := by nlinarith [hv.1, one_le_exp_iff.mpr hs.le]
  have hh : shiftH v s ≤ 1 := inv_le_one_of_one_le₀ hu
  calc
    _ ≤ ∑ i, |c i * shiftedBasis N v i s| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, M * shiftedBasis N v i s := by
      refine sum_le_sum fun i _ => ?_
      have h := shiftedBasis_nonneg hv i s
      rw [abs_mul, abs_of_nonneg h]
      exact mul_le_mul_of_nonneg_right (hc i) h
    _ ≤ _ := by
      rw [← mul_sum, shifted_partition hv]
      exact mul_le_of_le_one_right hm (pow_le_one₀
        (inv_nonneg.mpr (shift_mass_pos hv s).le) hh)

theorem shiftedSum_cont (hv : v ∈ Set.Icc 0 1) (c : Fin (N+1) → ℝ) :
    Continuous (shiftedSum c v) := by
  have hh : Continuous (shiftH v) :=
    Continuous.inv₀ (by fun_prop : Continuous (fun s => 1-v+v*exp s))
      (fun s => (shift_mass_pos hv s).ne')
  unfold shiftedSum
  refine continuous_finsetSum _ fun i _ => ?_
  dsimp only [shiftedBasis]
  fun_prop

/-- The degree does not enter the bound, including N = 0. -/
theorem cert_kernel_discs (hv : v ∈ Set.Icc 0 1) (c : Fin (N+1) → ℝ)
    (hM : 0 ≤ M) (hc : ∀ i, |c i| ≤ M) :
    ParameterDiscs globalX globalBeta (kernelIntegral (shiftedSum c v)) (24*M) :=
  transform_discs hM (shiftedSum_cont hv c).continuousOn (shiftedSum_bound hv c hc)

theorem cert_kernel_24 (hv : v ∈ Set.Icc 0 1) (c : Fin (N+1) → ℝ)
    (hM : 0 ≤ M) (hc : ∀ i, |c i| ≤ M) :
    ParameterDiscs globalX globalBeta
      (kernelIntegral (fun s => ((1-v+v*exp s)⁻¹)^6 *
        bernsteinValue c (v * exp s / (1-v+v*exp s)))) (24*M) := by
  have h := cert_kernel_discs hv c hM hc
  rw [funext (shiftedSum_eq hv c)] at h
  exact h

theorem polyTransform_discs (hv : v ∈ Set.Icc 0 1) (c : Fin 20 → ℝ)
    (hc : ∀ i, |c i| ≤ M) :
    ParameterDiscs globalX globalBeta (fun x β => polyTransform c x β v) (24*M) := by
  have he : shiftedSum (N := 19) c v = (fun s => ∑ i, c i * shifted v i s) := by
    funext s
    exact sum_congr rfl fun i _ => congrArg (c i * ·) (shifted_table v i s).symm
  have h := cert_kernel_discs (N := 19) hv c ((abs_nonneg _).trans (hc 0)) hc
  rw [he] at h
  exact h

end Unified.Local19
