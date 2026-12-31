import Unified.Theory08.Update
import Unified.Theory08.Variation

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Unified.Theory08

abbrev Test := ℝ → Measure ℝ → ℝ
def relative (F : Test) (z : ℝ) (n : Measure ℝ) (t x : ℝ) :=
  F (z*(1+x)) (update n t x) / z
def mass (B : ℝ → ℝ) : Test := fun z _ => z * B z
def single (B : ℝ → ℝ) : Test := fun z n => z * B z * G n
def pair (B : ℝ → ℝ) : Test := fun z n => z * B z * C n

variable {z : ℝ} {B : ℝ → ℝ} {n : Measure ℝ} [IsFiniteMeasure n]

omit [IsFiniteMeasure n] in
theorem mass_profile (hz : 0 < z) (t : ℝ) :
    Profile (relative (mass B) z n t) B z 1 1 0 := by
  intro x _
  unfold relative mass factor
  field_simp
  ring

theorem single_profile (hz : 0 < z) (t : ℝ) :
    Profile (relative (single B) z n t) B z (G n) (g t) 0 := by
  intro x hx
  rw [relative, single, G_update hx, factor]
  have hp : 0 < 1 + x := by positivity
  field_simp
  ring

theorem pair_profile (hz : 0 < z) (t : ℝ) :
    Profile (relative (pair B) z n t) B z (C n) (2*f n t-C n) (C n-2*f n t+1) := by
  intro x hx
  rw [relative, pair, C_update hx, factor]
  have hp : 0 < 1 + x := by positivity
  field_simp
  ring

def gaussian (μ : Measure ℝ) (F : Test) (z : ℝ) (n : Measure ℝ) :=
  ∫ t, rightD (rightD (relative F z n t)) 0 ∂μ

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

private theorem affine (u : ℝ → ℝ) (hu : Integrable u μ) (a b : ℝ) :
    (∫ t, a + b * u t ∂μ) = μ.real univ * a + b * ∫ t, u t ∂μ := by
  rw [integral_add (integrable_const _) (hu.const_mul _), integral_const, integral_const_mul,
    smul_eq_mul]

/-- The three integrated expressions at p=1. No beta transform at its singular endpoint. -/
theorem gaussian_tests (hz : 0 < z)
    (hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ B y) (hdd : DifferentiableAt ℝ (deriv B) z) :
    gaussian μ (mass B) z n = μ.real univ * (delta2 B z + delta B z) ∧
    gaussian μ (single B) z n =
      μ.real univ * G n * (delta2 B z - delta B z) + 2 * (∫ t, g t ∂μ) * delta B z ∧
    gaussian μ (pair B) z n =
      μ.real univ * C n * (2*B z - 3*delta B z + delta2 B z) -
      4 * (∫ t, f n t ∂μ) * (B z - delta B z) + 2 * μ.real univ * B z := by
  unfold gaussian
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [fun t => (mass_profile (n := n) hz t).second hd hdd]
    rw [integral_const, smul_eq_mul]
    ring
  · rw [show (fun t => rightD (rightD (relative (single B) z n t)) 0) =
        fun t => G n * (delta2 B z - delta B z) + (2*delta B z)*g t from by
          funext t
          rw [(single_profile (n := n) hz t).second hd hdd]
          ring, affine μ g g_int]
    ring
  · rw [show (fun t => rightD (rightD (relative (pair B) z n t)) 0) =
        fun t => (C n * (2*B z - 3*delta B z + delta2 B z) + 2*B z) +
          (4*(delta B z-B z))*f n t from by
          funext t
          rw [(pair_profile (n := n) hz t).second hd hdd]
          ring, affine μ (f n) (f_int n)]
    ring

end Unified.Theory08
