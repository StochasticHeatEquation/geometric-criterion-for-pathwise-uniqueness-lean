import SHEUnified.R2.ZeroStrip
import SHEUnified.R2.OpeningMass

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable

theorem zero_insert_comparison
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {c : ℝ≥0 → Ω → ℝ → ℝ} (pc : PredictableField F c)
    (A : Option (ℝ × ℝ)) {ξ ν : Ω → FiniteMeasure ℝ}
    (hξ : Measurable[F 0] ξ) (hν : Measurable[F 0] ν)
    {n l : ℕ} (I : Inserts F n) (J : Inserts F l)
    (hx : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, x ∈ spatialDomain A)
    (hsupp : ∀ᵐ ω ∂P, ∀ i, I.time i ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ spatialDomain A)
    (hi : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure)
    (ho : OrderedImpulses P 0 I J) :
    ∃ u v Y Z, StableEvolution D A 0 c u ξ (.inserted .empty I) Y ∧
      StableEvolution D none 0 c v ν (.inserted .empty J) Z ∧
      (∀ s ≤ 0, Ordered P 0 (Y s) (Z s) u v) ∧
      Y 0 =ᵐ[P] openingMass ξ I ∧ Z 0 =ᵐ[P] openingMass ν J := by
  have h1 := opening_mass_read (T := 0) A I hx hsupp
  have h2 := opening_mass_read (P := P) (T := 0) (ξ := ν) none J
    (by simp [spatialDomain]) (by simp [spatialDomain])
  obtain ⟨u,v,Y,Z,hy,hz,h⟩ := stable_zero_from_measures D MeasurableSet.empty
    Bornology.isBounded_empty A pc hξ hν (.inserted .empty I) (.inserted .empty J)
    h1 h2 (opening_mass_order hi ho)
  exact ⟨u,v,Y,Z,hy,hz,h,opening_state_eq D hy h1,opening_state_eq D hz h2⟩

theorem zero_density_comparison
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {c : ℝ≥0 → Ω → ℝ → ℝ} (pc : PredictableField F c)
    (A : Option (ℝ × ℝ)) {ξ ν : Ω → FiniteMeasure ℝ}
    (hξ : Measurable[F 0] ξ) (hν : Measurable[F 0] ν)
    {q r : Ω × ℝ≥0 × ℝ → ℝ} (hq : Density F P 0 q) (hr : Density F P 0 r)
    (hx : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, x ∈ spatialDomain A)
    (hi : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure) :
    ∃ u v Y Z, StableEvolution D A 0 c u ξ (originalSources (.density .empty q hq)) Y ∧
      StableEvolution D none 0 c v ν (originalSources (.density .empty r hr)) Z ∧
      (∀ s ≤ 0, Ordered P 0 (Y s) (Z s) u v) ∧ Y 0 =ᵐ[P] ξ ∧ Z 0 =ᵐ[P] ν := by
  have h1 : ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) →
      evaluate ξ φ =ᵐ[P] givenStart A ξ (originalSources (.density .empty q hq)) 0 φ :=
    fun φ _ _ _ => opening_density_read (T := 0) (F := F) A q hq.meas
      (by simp [zero_box]) hx φ
  have h2 : ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) →
      evaluate ν φ =ᵐ[P] givenStart none ν (originalSources (.density .empty r hr)) 0 φ :=
    fun φ _ _ _ => opening_density_read (T := 0) (F := F) none r hr.meas
      (by simp [zero_box]) (by simp [spatialDomain]) φ
  obtain ⟨u,v,Y,Z,hy,hz,h⟩ := stable_zero_from_measures D MeasurableSet.empty
    Bornology.isBounded_empty A pc hξ hν (originalSources (.density .empty q hq))
    (originalSources (.density .empty r hr)) h1 h2 hi
  exact ⟨u,v,Y,Z,hy,hz,h,opening_state_eq D hy h1,opening_state_eq D hz h2⟩

end SHEUnified.R2

