import Unified.ResolveIdentifyCode

/-! Laplace law identification for arbitrary random finite nonnegative measures
on the real line. A countable family of compactly supported tests suffices,
so null sets may depend on individual tests in conditional applications. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Resolve
open Unified.Gaussian

/-- Lists allow repeated coordinates and the empty product. -/
def determiningTest (l : List ProbeIndex) : ℝ →ᵇ ℝ :=
  l.foldr (fun i g => probe i + g) 0

lemma determiningTest_nonneg (l : List ProbeIndex) (x : ℝ) : 0 ≤ determiningTest l x := by
  induction l with
  | nil => exact le_refl _
  | cons i l ih => exact add_nonneg (probe_nonneg i x) ih

lemma determiningTest_compact (l : List ProbeIndex) : HasCompactSupport (determiningTest l) := by
  induction l with
  | nil => exact HasCompactSupport.zero
  | cons i l ih => exact (probe_compact i).add ih

lemma determiningTest_integrable (l : List ProbeIndex) : Integrable (determiningTest l) :=
  (determiningTest l).continuous.integrable_of_hasCompactSupport (determiningTest_compact l)

lemma monomial_code (l : List ProbeIndex) (μ : FiniteMeasure ℝ) :
    monomial l (code μ) = Real.exp (-pair μ (determiningTest l)) := by
  induction l with
  | nil => simp [monomial,determiningTest,pair]
  | cons i l ih =>
    change Real.exp (-pair μ (probe i)) * monomial l (code μ) =
      Real.exp (-(∫ x, probe i x + determiningTest l x ∂(μ : Measure ℝ)))
    rw [ih,← Real.exp_add, integral_add ((probe i).integrable _)
      ((determiningTest l).integrable _),neg_add]
    rfl

variable {P Q : Measure (FiniteMeasure ℝ)} [IsFiniteMeasure P] [IsFiniteMeasure Q]

theorem laplace_ext_countable (h : ∀ l : List ProbeIndex,
    (∫ μ, Real.exp (-pair μ (determiningTest l)) ∂P) =
     ∫ μ, Real.exp (-pair μ (determiningTest l)) ∂Q) : P = Q := by
  apply code_law_injective
  apply cube_ext
  intro l
  rw [integral_map measurable_code.aemeasurable (monomial l).continuous.aestronglyMeasurable,
    integral_map measurable_code.aemeasurable (monomial l).continuous.aestronglyMeasurable]
  simp_rw [monomial_code]
  exact h l

theorem laplace_ext (h : ∀ f : ℝ →ᵇ ℝ, (∀ x, 0 ≤ f x) → Integrable f →
    (∫ μ, Real.exp (-pair μ f) ∂P) = ∫ μ, Real.exp (-pair μ f) ∂Q) :
    P = Q :=
  laplace_ext_countable fun l =>
    h (determiningTest l) (determiningTest_nonneg l) (determiningTest_integrable l)

/-- The two families may in particular be conditional distributions. Only the
individual Laplace transform identities need to hold almost surely. -/
theorem laplace_ext_ae {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {R S : Ω → Measure (FiniteMeasure ℝ)}
    [∀ ω, IsFiniteMeasure (R ω)] [∀ ω, IsFiniteMeasure (S ω)]
    (h : ∀ f : ℝ →ᵇ ℝ, (∀ x, 0 ≤ f x) → Integrable f → ∀ᵐ ω ∂ν,
      (∫ μ, Real.exp (-pair μ f) ∂R ω) = ∫ μ, Real.exp (-pair μ f) ∂S ω) :
    R =ᵐ[ν] S := by
  filter_upwards [ae_all_iff.mpr fun l =>
    h (determiningTest l) (determiningTest_nonneg l) (determiningTest_integrable l)] with ω hw
  exact laplace_ext_countable hw

end Unified.Resolve
