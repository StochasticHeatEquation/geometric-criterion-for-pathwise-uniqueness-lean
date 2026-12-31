import Unified.Theory08.Variation
import Unified.Stable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set
noncomputable section
namespace Unified.Theory08

def physical (z ρ : ℝ) (u : ℝ → ℝ) (w : ℝ) := z * u (ρ*w)

variable {u : ℝ → ℝ} {ρ z : ℝ}

/-- Relative mark ρw with ρ=p₁(y)/z. -/
theorem physical_deriv (z : ℝ) (hρ : 0 < ρ) {w : ℝ} (hw : 0 ≤ w)
    (hd : DifferentiableWithinAt ℝ u (Ici 0) (ρ*w)) :
    rightD (physical z ρ u) w = z * (rightD u (ρ*w) * ρ) := by
  have dh := ((hasDerivAt_id' w).const_mul ρ).hasDerivWithinAt (s := Ici 0)
  have h := hd.hasDerivWithinAt.comp w dh (fun _ hx => mul_nonneg hρ.le hx)
  unfold physical
  simpa [rightD, Function.comp_def] using
    (h.const_mul z).derivWithin (uniqueDiffOn_Ici 0 w hw)

theorem physical_error (z : ℝ) (hρ : 0 < ρ)
    (hd : DifferentiableWithinAt ℝ u (Ici 0) 0) (w : ℝ) :
    compError (physical z ρ u) w = z * compError u (ρ*w) := by
  rw [compError, physical_deriv z hρ le_rfl (by simpa using hd)]
  simp only [physical, compError, mul_zero]
  ring

def levy (α : Stable.Index) (u : ℝ → ℝ) :=
  ∫ x in Ioi (0 : ℝ), compError u x * Stable.density α x

/-- Change of variables for the full compensated integrand. As with all Bochner
identities, finiteness is separate from this transport equality. -/
theorem levy_physical (α : Stable.Index) (z : ℝ) (hρ : 0 < ρ)
    (hd : DifferentiableWithinAt ℝ u (Ici 0) 0) :
    levy α (physical z ρ u) = z * ρ ^ α.val * levy α u := by
  let v := fun x => compError u x * Stable.density α x
  have he : ∀ w : ℝ, 0 < w → compError (physical z ρ u) w * Stable.density α w =
      (z * ρ ^ α.val * ρ) * v (ρ*w) := by
    intro w hw
    rw [physical_error z hρ hd]
    dsimp [v, Stable.density]
    rw [Real.mul_rpow hρ.le hw.le, show (-1 - α.val) = -(1 + α.val) by ring,
      Real.rpow_neg hρ.le, Real.rpow_add hρ, Real.rpow_one]
    have ht := Real.rpow_pos_of_pos hρ α.val
    field_simp
  unfold levy
  rw [setIntegral_congr_fun (s := Ioi (0:ℝ)) (f := fun x => compError (physical z ρ u) x * Stable.density α x) measurableSet_Ioi (g := fun w => (z * ρ ^ α.val * ρ) * v (ρ*w))
      (fun w hw => he w hw),
    integral_const_mul, integral_comp_mul_left_Ioi v 0 hρ, mul_zero, smul_eq_mul]
  change _ = z * ρ ^ α.val * ∫ x in Ioi (0 : ℝ), v x
  field_simp

theorem physical_second (z : ℝ) (hρ : 0 < ρ)
    (hd : DifferentiableOn ℝ u (Ici 0))
    (hdd : DifferentiableWithinAt ℝ (rightD u) (Ici 0) 0) :
    rightD (rightD (physical z ρ u)) 0 = z * ρ^2 * rightD (rightD u) 0 := by
  have dh := ((hasDerivAt_id' (0 : ℝ)).const_mul ρ).hasDerivWithinAt (s := Ici 0)
  have h0 : DifferentiableWithinAt ℝ (rightD u) (Ici 0) (ρ*0) := by simpa using hdd
  have h := h0.hasDerivWithinAt.comp 0 dh (fun _ hx => mul_nonneg hρ.le hx)
  have hh := ((h.mul_const ρ).const_mul z).congr_of_mem
    (f₁ := rightD (physical z ρ u)) (fun w hw =>
      physical_deriv z hρ hw (hd _ (mul_nonneg hρ.le hw))) self_mem_Ici
  rw [rightD, hh.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)]
  simp only [rightD, mul_zero]
  ring

theorem mass_exponent {α j d : ℝ} (hz : 0 < z) (hd : α - 1 = d + (j - 1)) :
    z * z ^ j / z ^ α = z ^ (1 - d : ℝ) := by
  rw [show (1 - d : ℝ) = 1 + j - α by linarith, Real.rpow_sub hz, Real.rpow_add hz,
    Real.rpow_one]

theorem gaussian_scale {a : ℝ} (hz : 0 < z) :
    z * (a/z)^2 = a^2/z := by field_simp

end Unified.Theory08
