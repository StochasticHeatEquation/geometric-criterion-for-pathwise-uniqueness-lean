import Unified.LinearInputs16.DirichletEigen
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace BigOperators
namespace Unified.LinearInputs16

theorem compact_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-1:ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-1:ℝ) 1) hf.continuousOn
  exact (integrable_const C).mono' hf.measurable.aestronglyMeasurable (hμ.mono hC)

theorem compact_moment_ext (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (-1:ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Icc (-1:ℝ) 1)
    (h : ∀ n : ℕ, (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν) : μ = ν := by
  have hpoly (p : Polynomial ℝ) : (∫ x, p.eval x ∂μ) = ∫ x, p.eval x ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
        simp only [Polynomial.eval_add]
        rw [integral_add (compact_integrable μ hμ p.continuous) (compact_integrable μ hμ q.continuous),
          integral_add (compact_integrable ν hν p.continuous) (compact_integrable ν hν q.continuous),hp,hq]
    | monomial n a => simp only [Polynomial.eval_monomial,integral_const_mul,h]
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  by_contra hneq
  let d : ℝ := |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hneq)
  let M : ℝ := μ.real univ + ν.real univ
  have hM : 0 ≤ M := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  let ε := d/(M+1)
  have hε : 0 < ε := div_pos hd (by linarith)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f f.continuous.continuousOn ε hε
  have h1 : |(∫ x, p.eval x ∂μ) - ∫ x, f x ∂μ| ≤ ε * μ.real univ := by
    rw [← integral_sub (compact_integrable μ hμ p.continuous) f.integrable,← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (hμ.mono fun x hx => (hp x hx).le)
  have h2 : |(∫ x, p.eval x ∂ν) - ∫ x, f x ∂ν| ≤ ε * ν.real univ := by
    rw [← integral_sub (compact_integrable ν hν p.continuous) f.integrable,← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (hν.mono fun x hx => (hp x hx).le)
  have h1' : |(∫ x, f x ∂μ) - ∫ x, p.eval x ∂μ| ≤ ε * μ.real univ := by
    rw [abs_sub_comm]
    exact h1
  have h2' : |(∫ x, p.eval x ∂μ) - ∫ x, f x ∂ν| ≤ ε * ν.real univ := by
    rw [hpoly p]
    exact h2
  have hDM : d ≤ ε*M := by
    unfold d M
    rw [mul_add]
    exact (abs_sub_le _ (∫ x, p.eval x ∂μ) _).trans (add_le_add h1' h2')
  have hEq : ε*(M+1)=d := by unfold ε; field_simp
  nlinarith

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.compact_moment_ext
