import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Tactic.Linarith

/-! v8 zoom-boundary-hits-proof, final conditional probability step.
FM and K follow Local17.Physical.Law. For a fixed m, E is the terminal
event of m distinct boundary points. The neighbourhood and all constants
may depend on m and L. No independence or common exceptional set is used. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Unified.Local19
local notation "FM" => FiniteMeasure ℝ

/-- On a nonempty box, uniform access of size p followed by a total failure
budget of at most one half gives a lower bound p/2 on the infimum of H_m.
The intermediate state may already be in zoom coordinates. The composition
hypothesis identifies its continuation with the physical time-one law. -/
theorem many_pair_bind (m : ℕ) (L : ℝ) {box : ℝ → Set FM}
    (hne : (box L).Nonempty)
    {K : ℝ≥0 → Kernel FM FM} {P Q : Kernel FM FM} [IsMarkovKernel Q]
    {O E regular : Set FM} (mo : MeasurableSet O) (me : MeasurableSet E)
    {badSite occupied : Fin m → Set FM} {a b : FM → Fin m → ℝ}
    (prob : ∀ μ ∈ box L, IsProbabilityMeasure (P μ))
    (step : ∀ μ ∈ box L, K 1 μ = (P μ).bind Q)
    {p : ℝ} (hp : 0 < p) (access : ∀ μ ∈ box L, p ≤ (P μ).real O)
    (hs : ∀ η ∈ O, ∀ i, (Q η).real (badSite i) ≤ a η i)
    (ho : ∀ η ∈ O, ∀ i, (Q η).real (occupied i) ≤ b η i)
    (budget : ∀ η ∈ O, ∑ i, (a η i + b η i) ≤ 1/2)
    (full : ∀ η ∈ O, ∀ᵐ ξ ∂Q η, ξ ∈ regular)
    (hit : ∀ ξ ∈ regular, (∀ i, ξ ∉ badSite i) → (∀ i, ξ ∉ occupied i) → ξ ∈ E) :
    0 < p/2 ∧ (∀ μ ∈ box L, p/2 ≤ (K 1 μ).real E) ∧
      p/2 ≤ sInf ((fun μ => (K 1 μ).real E) '' box L) := by
  -- Local replay of Unified.Local18.bind_lower (1f2796364, BoxAccess.lean).
  -- The isolated runner exports only Local19, so keep this proof local.
  have bind_lower {P : Measure FM} [IsProbabilityMeasure P] {Q : Kernel FM FM}
      [IsMarkovKernel Q] {O E : Set FM} (mo : MeasurableSet O) (me : MeasurableSet E)
      (localBound : ∀ η ∈ O, 1/2 ≤ (Q η).real E) :
      P.real O / 2 ≤ (P.bind Q).real E := by
    have b : ENNReal.ofReal (1/2) * P O ≤ P.bind Q E := by
      rw [Measure.bind_apply me Q.measurable.aemeasurable, ← setLIntegral_const,
        ← lintegral_indicator mo]
      apply lintegral_mono
      intro η
      by_cases hη : η ∈ O
      · rw [indicator_of_mem hη]
        have e := ENNReal.ofReal_le_ofReal (localBound η hη)
        rw [ofReal_measureReal] at e
        exact e
      rw [indicator_of_notMem hη]
      exact zero_le
    have : IsProbabilityMeasure (P.bind Q) := by
      constructor
      rw [Measure.bind_apply .univ Q.aemeasurable]
      simp
    have e := ENNReal.toReal_mono (measure_ne_top (P.bind Q) E) b
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at e
    exact le_trans (by rw [Measure.real]; linarith : P.real O / 2 ≤ 1/2 * (P O).toReal) e
  have localBound (η : FM) (hη : η ∈ O) : 1/2 ≤ (Q η).real E := by
    let fail (i : Fin m) := badSite i ∪ occupied i
    have cover : Eᶜ ≤ᵐ[Q η] ⋃ i, fail i := by
      filter_upwards [full η hη] with ξ hξ
      intro hn
      by_contra h
      exact hn (hit ξ hξ
        (fun i hi => h (mem_iUnion.mpr ⟨i, Or.inl hi⟩))
        (fun i hi => h (mem_iUnion.mpr ⟨i, Or.inr hi⟩)))
    have hfail : (Q η).real Eᶜ ≤ 1/2 := calc
      (Q η).real Eᶜ ≤ (Q η).real (⋃ i, fail i) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae cover)
      _ ≤ ∑ i, (Q η).real (fail i) := measureReal_iUnion_fintype_le fail
      _ ≤ ∑ i, (a η i + b η i) := Finset.sum_le_sum fun i _ =>
        (measureReal_union_le (μ := Q η) (badSite i) (occupied i)).trans
          (add_le_add (hs η hη i) (ho η hη i))
      _ ≤ 1/2 := budget η hη
    rw [measureReal_compl me, probReal_univ] at hfail
    linarith
  -- Local18.uniform_pair_lower with the same p for every starting law.
  have pointwise (μ : FM) (hμ : μ ∈ box L) : p/2 ≤ (K 1 μ).real E := by
    have := prob μ hμ
    rw [step μ hμ]
    exact (div_le_div_of_nonneg_right (access μ hμ) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (bind_lower mo me localBound)
  refine ⟨half_pos hp, pointwise, le_csInf (hne.image _) ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact pointwise μ hμ

end Unified.Local19
