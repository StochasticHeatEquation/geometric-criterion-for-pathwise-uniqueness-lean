import Unified.Theory13.Mass
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
noncomputable section
namespace Unified.Theory13

variable {D : Finset ℤ} {l α ε : ℝ} {x v e : ℤ → ℝ} {κ : Measure ℝ}

theorem weighted_shift (D : Finset ℤ) (x v : ℤ → ℝ) (k : ℤ) :
    ∑ i ∈ D, x i * ext0 D v (i + k) =
      ∑ j ∈ D, v j * ext0 D x (j - k) := by
  calc
    _ = ∑ i ∈ D, ∑ j ∈ D, if i + k = j then x i * v j else 0 := by
      simp [ext0, mul_ite]
    _ = _ := by
      rw [Finset.sum_comm]
      simp [← eq_sub_iff_add_eq, ext0, mul_ite, mul_comm]

theorem heat_symmetric (D : Finset ℤ) (l : ℝ) (x v : ℤ → ℝ) :
    ∑ i ∈ D, x i * heat D l v i = ∑ i ∈ D, v i * heat D l x i := by
  simp only [heat, ← mul_div_assoc, mul_sub, mul_add, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h := weighted_shift D x v (-1)
  simp only [← sub_eq_add_neg, sub_neg_eq_add] at h
  rw [h, weighted_shift D x v 1, add_comm]
  have hc : ∑ i ∈ D, x i * (2 * v i) = ∑ i ∈ D, v i * (2 * x i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hc]

def laplace (D : Finset ℤ) (l : ℝ) (x v : ℤ → ℝ) :=
  Real.exp (-(l * ∑ i ∈ D, x i * v i))

theorem laplace_jump (hl : 0 < l) (x v : ℤ → ℝ) {i : ℤ} (hi : i ∈ D) (z : ℝ) :
    laplace D l x (fun j => v j + if i = j then z / l else 0) =
      laplace D l x v * Real.exp (-(x i * z)) := by
  unfold laplace
  rw [← Real.exp_add]
  congr 1
  simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq, ite_eq_left hi]
  rw [mul_left_comm l (x i), mul_div_cancel₀ _ hl.ne', neg_add]

def remainder (r z : ℝ) := Real.exp (-(r * z)) - 1 + r * z

/-- Combine the negative jump increment with the positive reaction term
of the dual exponential. Neither term is split at zero cutoff. -/
theorem dual_site (r : ℝ) (hk : Integrable (fun z => z) (κ.restrict (Ici ε)))
    (hr : Integrable (remainder r) κ) :
    (∫ z in Ici ε, Real.exp (-(r * z)) - 1 ∂κ) + r * (∫ z in Ici ε, z ∂κ) =
      ∫ z in Ici ε, remainder r z ∂κ := by
  have hi : Integrable (fun z => r * z) (κ.restrict (Ici ε)) := hk.const_mul r
  have h : (fun z => Real.exp (-(r * z)) - 1) = fun z => remainder r z - r * z := by
    funext z
    simp [remainder]
  rw [h, integral_sub hr.restrict hi, integral_const_mul, sub_add_cancel]

/-- Pointwise comparison of the two generator expressions after the
forward noise exponent has been evaluated. No endpoint identity is assumed. -/
theorem generator_le (hl : 0 < l) (he : ∀ i ∈ D, e i = 0 ∨ e i = 1)
    (hv : ∀ i ∈ D, 0 ≤ v i)
    (hk : Integrable (fun z => z) (κ.restrict (Ici ε)))
    (hr : ∀ i ∈ D, Integrable (remainder (x i)) κ) (α : ℝ) :
    -(l * laplace D l x v) * (∑ i ∈ D, x i * heat D l v i) +
      l * laplace D l x v * (∑ i ∈ D, e i * (v i) ^ α *
        ((∫ z in Ici ε, Real.exp (-(x i * z)) - 1 ∂κ) + x i * (∫ z in Ici ε, z ∂κ))) ≤
    -(l * laplace D l x v) * (∑ i ∈ D, v i * heat D l x i) +
      l * laplace D l x v * (∑ i ∈ D, e i * (v i) ^ α * ∫ z, remainder (x i) z ∂κ) := by
  rw [heat_symmetric]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_)
    (mul_nonneg hl.le (Real.exp_pos _).le))
  intro i hi
  rw [dual_site _ hk (hr i hi)]
  have h : 0 ≤ e i := by rcases he i hi with h | h <;> simp [h]
  refine mul_le_mul_of_nonneg_left (setIntegral_le_integral (hr i hi) ?_)
    (mul_nonneg h (Real.rpow_nonneg (hv i hi) _))
  exact ae_of_all _ fun z => by
    change 0 ≤ remainder (x i) z
    unfold remainder
    linarith [Real.add_one_le_exp (-(x i * z))]

#print axioms laplace_jump
#print axioms generator_le
end Unified.Theory13
