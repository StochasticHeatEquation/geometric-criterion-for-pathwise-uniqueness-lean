import Unified.Theory02.Moments
import Unified.Theory02.Rows
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Unified.Theory02

abbrev Lsq := Lp ℝ 2 (volume : Measure ℝ)

def test (j : ℕ) (x : ℝ) := x^j * exp (-(x^2)/2)

theorem test_mul (j k : ℕ) (x : ℝ) :
    test j x * test k x = weight (j+k) x := by
  unfold test weight
  rw [mul_mul_mul_comm, ← exp_add, pow_add]
  ring_nf

theorem test_mem (j : ℕ) : MemLp (test j) 2 (volume : Measure ℝ) := by
  have h : Continuous (test j) := by unfold test; fun_prop
  apply (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
  simp only [sq, test_mul]
  exact weight_integrable _

def basis (j : ℕ) : Lsq := (test_mem j).toLp (test j)

theorem test_inner (j : ℕ) {n : ℝ → ℝ} (hn : MemLp n 2 (volume : Measure ℝ)) :
    ⟪basis j, hn.toLp n⟫_ℝ = ∫ x, test j x * n x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(test_mem j).coeFn_toLp, hn.coeFn_toLp] with x hx hy
  unfold basis
  rw [hx, hy, Real.inner_apply, mul_comm]

theorem basis_inner (j k : ℕ) : ⟪basis j,basis k⟫_ℝ = moment (j+k) := by
  change ⟪basis j,(test_mem k).toLp (test k)⟫_ℝ = _
  rw [test_inner]
  simp only [moment, test_mul]

theorem gaussianMass : Entries mass (basis 0) (basis 2) := by
  obtain ⟨a,b,c,_⟩ := fourMoments
  constructor <;> rw [basis_inner]
  · exact a
  · exact b
  · exact c

theorem gaussianDerivative :
    Entries derivGram (-(basis 1)) ((2:ℝ) • basis 1 - basis 3) := by
  obtain ⟨_,a,b,c⟩ := fourMoments
  apply derivativeEntries <;> rw [basis_inner]
  · exact a
  · exact b
  · exact c

theorem density_projection {n : ℝ → ℝ} (hn : MemLp n 2 (volume : Measure ℝ)) (a b : ℝ) :
    2*(a*(∫ x, test 0 x * n x) + b*(∫ x, test 2 x * n x)) -
      mass.q a b - (∫ x, n x ^ 2) ≤ 0 := by
  have h : ‖hn.toLp n‖^2 = ∫ x, n x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hn.coeFn_toLp] with x hx
    rw [hx, Real.inner_apply, sq]
  exact projection gaussianMass (test_inner 0 hn) (test_inner 2 hn) h a b

#print axioms gaussianMass
#print axioms gaussianDerivative
#print axioms density_projection
end Unified.Theory02
