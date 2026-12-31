import SHEUnified.R2.ImpulseReadExcess
import SHEUnified.R2.Superposition
import SHEUnified.R2.StablePair
import SHEUnified.R2.ComparisonCoefficient
import SHEUnified.R2.OriginalRemoval
import SHEUnified.R2.StableSources
import SHEUnified.R2.HorizonRestriction
import SHEUnified.R2.CoefficientVersion

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open scoped Unified.Conv

/-- Recover the equations in the same bounded representative for all
three whole-line evolutions. This changes neither states nor fields. -/
theorem whole_insert_formulas
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0} {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {c d u : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hd : Multiplier F U d L)
    (he : SameCoefficient P T univ c U d)
    {ξ : Ω → FiniteMeasure ℝ} {n : ℕ} {I : Inserts F n}
    {Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    (h : StableEvolution D none T c u ξ (.inserted .empty I) Y) :
    Full D freeHeat T U d u (beforeInput I (startFlow ξ) impulseFlow) ∧
    ∀ s ≤ T, FullFormulas D s U d u (Y s) (heatTest s) (insertStart s (heatTest s) ξ I) := by
  let R : MildSource F P T := .inserted .empty I
  have hx : Full D freeHeat T univ c u (givenField none ξ (originalSources R)) := h.2.1
  rw [original_sources_field] at hx
  refine ⟨full_horizon_transport D hu hb free_heat_restricts pc hd he
    ⟨hx.1,hx.2.1,hx.2.2 T le_rfl⟩,?_⟩
  intro s hs
  have hy : FullFormulas D s univ c u (Y s) (heatTest s)
      (givenStart none ξ (originalSources R) s) := (h.2.2.2.2.1 s hs).1
  rw [original_sources_state] at hy
  exact full_formula_transport D MeasurableSet.univ hu (fun _ hφ => heatTest_meas s hφ)
    pc hd.pred hx.1 (same_coefficient_prefix he hs) hy

/-- The killed and lower full solutions have the same input. For the
larger full solution, both the length and the stopping times of the list
are arbitrary. Comparison is at the union of all insertion times. -/
theorem stable_order_larger_inserts
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0} {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {c w u v z : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {ξ ν : Ω → FiniteMeasure ℝ} {n l : ℕ} {I : Inserts F n} {J : Inserts F l}
    (hi : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure) (ho : OrderedImpulses P T I J)
    {W X Y N : ℝ≥0 → Ω → FiniteMeasure ℝ}
    (hw : ∀ s ≤ T, Ordered P T (W s) (X s) w u)
    (hx : StableEvolution D none T c u ξ (.inserted .empty I) X)
    (hy : StableEvolution D none T c v (fun ω => measure_excess (ξ ω) (ν ω))
      (.inserted .empty (residualInserts I J)) Y)
    (hn : StableEvolution D none T c z ν (.inserted .empty J) N) :
    ∀ s ≤ T, Ordered P T (W s) (N s) w z := by
  obtain ⟨d,hd,_,_,he,_⟩ := nonnegative_driver_version D hu pc hL hbound
  obtain ⟨fx,sx⟩ := whole_insert_formulas D hu hb pc hd he hx
  obtain ⟨fy,sy⟩ := whole_insert_formulas D hu hb pc hd he hy
  obtain ⟨fn,sn⟩ := whole_insert_formulas D hu hb pc hd he hn
  intro s hs
  refine order_by_excess D hu hb freeHeat hd hs (fun _ hφ => heatTest_meas s hφ.1)
    (hw s hs) (hy.2.2.1.mono fun _ h => h.mono fun _ hp => hp.1)
    fx fy fn (sx s hs) (sy s hs) (sn s hs) (split_insert_hilbert ho hi) ?_
  rintro φ ⟨hm,B,hB⟩
  filter_upwards [split_insert_tests ho hi] with ω h
  exact (h s hs (heatTest s) φ ⟨heatTest_meas s hm,B,heatTest_bound s hm hB⟩).2

end SHEUnified.R2
