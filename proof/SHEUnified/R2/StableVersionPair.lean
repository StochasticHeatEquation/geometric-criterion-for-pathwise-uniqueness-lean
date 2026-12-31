import SHEUnified.R2.StablePair
import SHEUnified.R2.ComparisonCoefficient
import SHEUnified.R2.StableSources

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open scoped Unified.Conv

/-- Ordinary finite-mass density and discrete sources on the original
driver. The capped families may have been constructed with a bounded
representative of the same predictable multiplier on the given horizon. -/
theorem stable_pair_of_version
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0} {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (A : Option (ℝ × ℝ)) {c d : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    (pd : PredictableField F d) (he : SameCoefficient P T U c U d)
    {ξ ν : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) (hν : Measurable[F 0] ν)
    (R Q : MildSource F P T)
    {H K : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    (hH : ∀ i : ℕ, Capped D (stableHeat A) T U (i+1 : ℝ) d (H i) (stableInput ξ R A))
    (hK : ∀ i : ℕ, Capped D freeHeat T U (i+1 : ℝ) d (K i) (stableInput ν Q none))
    (hf : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ H i p.1 ω p.2 ∧ H i p.1 ω p.2 ≤ K i p.1 ω p.2)
    (hread : ∀ s ≤ T, ∃ X N : ℕ → Ω → FiniteMeasure ℝ,
      CapFormulas D s U d H X (stableTest A s) (stableStart ξ R A s) ∧
      CapFormulas D s U d K N (heatTest s) (stableStart ν Q none s) ∧
      ∀ i, ∀ᵐ ω ∂P, (X i ω).toMeasure ≤ (N i ω).toMeasure) :
    ∃ u v Y Z, StableEvolution D A T c u ξ (originalSources R) Y ∧
      StableEvolution D none T c v ν (originalSources Q) Z ∧
      ∀ s ≤ T, Ordered P T (Y s) (Z s) u v := by
  have ready : ∀ s : ℝ≥0, ∃ X N : ℕ → Ω → FiniteMeasure ℝ, s ≤ T →
      CapFormulas D s U d H X (stableTest A s) (stableStart ξ R A s) ∧
      CapFormulas D s U d K N (heatTest s) (stableStart ν Q none s) ∧
      ∀ i, ∀ᵐ ω ∂P, (X i ω).toMeasure ≤ (N i ω).toMeasure := by
    intro s
    by_cases hs : s ≤ T
    · obtain ⟨X,N,h⟩ := hread s hs
      exact ⟨X,N,fun _ => h⟩
    exact ⟨0,0,fun h => (hs h).elim⟩
  choose X N hx using ready
  obtain ⟨hl,hl'⟩ := caps_original_input D hu (stableHeat A) pc pd
    (same_coefficient_symm he) (X := X) (Z := stableStart ξ R A)
    (stable_test_measurable A) hH (fun s hs => (hx s hs).1)
  obtain ⟨hr,hr'⟩ := caps_original_input D hu (stableHeat none) pc pd
    (same_coefficient_symm he) (X := N) (Z := stableStart ν Q none)
    (stable_test_measurable none) hK (fun s hs => (hx s hs).2.1)
  refine stable_pair_from_caps D hu hb A pc hL hbound hξ hν
    (originalSources R) (originalSources Q) (H := H) (K := K) ?_ ?_ hf ?_
  · rw [original_sources_field]
    exact hl
  · rw [original_sources_field]
    exact hr
  intro s hs
  rw [original_sources_state,original_sources_state]
  exact ⟨X s,N s,hl' s hs,hr' s hs,(hx s hs).2.2⟩

end SHEUnified.R2
