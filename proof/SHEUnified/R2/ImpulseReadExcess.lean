import SHEUnified.R2.ImpulseExcess
import Unified.Theory10.Realized
import Unified.Theory10.BandSource

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10
open Classical

/-- The deterministic contribution to the field from one impulse, at
a specified point. The strict cutoff excludes simultaneous insertions. -/
def earlierFlow
    (p : ℝ × ℝ) (r : WithTop ℝ≥0) : FiniteMeasure ℝ →+ ℝ where
  toFun μ := if r < (p.1.toNNReal : WithTop ℝ≥0) then impulseFlow r μ p else 0
  map_zero' := by simp [impulseFlow,HeatStart.evolve]
  map_add' μ ν := by
    by_cases h : r < (p.1.toNNReal : WithTop ℝ≥0)
    · simp only [ite_eq_left h,impulseFlow,HeatStart.evolve,FiniteMeasure.toMeasure_add]
      by_cases hp : 0 < p.1 - r.untopA
      · exact integral_add_measure (HeatStart.slice_integrable μ hp p.2)
          (HeatStart.slice_integrable ν hp p.2)
      simp [heatKernel,hp]
    simp only [ite_eq_right h,add_zero]

/-- A terminal reading with either the strict past or the closed endpoint.
The cutoff is independent of the mass, including at time zero. -/
def timedReading
    (C : Set (WithTop ℝ≥0)) {f : ℝ≥0 × ℝ → ℝ} {B : ℝ}
    (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ B) (r : WithTop ℝ≥0) : FiniteMeasure ℝ →+ ℝ where
  toFun μ := if r ∈ C then impulseTest f r μ else 0
  map_zero' := by simp [impulseTest,massRead]
  map_add' μ ν := by
    by_cases h : r ∈ C
    · simp only [ite_eq_left h,impulseTest,massRead,FiniteMeasure.toMeasure_add]
      exact integral_add_measure (massRead_mem hf hb r.untopA μ) (massRead_mem hf hb r.untopA ν)
    simp [h]

theorem split_before_input
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {n l : ℕ} {T : ℝ≥0} {I : Inserts F n} {J : Inserts F l} (ho : OrderedImpulses P T I J)
    {ξ ν : Ω → FiniteMeasure ℝ} (hi : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure) :
    let K := residualInserts I J
    let ρ := fun ω => measure_excess (ξ ω) (ν ω)
    ∀ᵐ ω ∂P, ∀ p : ℝ × ℝ, p.1.toNNReal ≤ T →
      beforeInput J (startFlow ν) impulseFlow ω p =
        beforeInput I (startFlow ξ) impulseFlow ω p +
        beforeInput K (startFlow ρ) impulseFlow ω p := by
  filter_upwards [hi,split_impulse_read ho] with ω he hw p hp
  have ha : ((p.1.toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ T := WithTop.coe_le_coe.mpr hp
  have h := hw (earlierFlow p) fun r hr μ => by
    change (if r < (p.1.toNNReal : WithTop ℝ≥0) then impulseFlow r μ p else 0) = 0
    exact ite_eq_right (ha.trans hr.le).not_gt
  unfold beforeInput startFlow
  rw [excess_start_flow he]
  have key := congrArg (fun z : ℝ => HeatStart.evolve (ξ ω) p.1 p.2 +
    HeatStart.evolve (measure_excess (ξ ω) (ν ω)) p.1 p.2 + z) h
  exact key.trans (add_add_add_comm _ _ _ _)

theorem split_insert_tests
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {n l : ℕ} {T : ℝ≥0} {I : Inserts F n} {J : Inserts F l} (ho : OrderedImpulses P T I J)
    {ξ ν : Ω → FiniteMeasure ℝ} (hi : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure) :
    let K := residualInserts I J
    let ρ := fun ω => measure_excess (ξ ω) (ν ω)
    ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ (L : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ) (φ : ℝ → ℝ),
      BTest (L φ) →
      priorStart s L ν J φ ω = priorStart s L ξ I φ ω + priorStart s L ρ K φ ω ∧
      insertStart s L ν J φ ω = insertStart s L ξ I φ ω + insertStart s L ρ K φ ω := by
  filter_upwards [hi,split_impulse_read ho] with ω he hw s hs L φ ht
  obtain ⟨hm,B,hb⟩ := ht
  have ha : (s : WithTop ℝ≥0) ≤ T := WithTop.coe_le_coe.mpr hs
  have key (C : Set (WithTop ℝ≥0)) (hC : C ⊆ Iic (s : WithTop ℝ≥0)) :=
    hw (timedReading C hm hb) fun r hr μ => by
      change (if r ∈ C then impulseTest (L φ) r μ else 0) = 0
      exact ite_eq_right fun h => (hr.not_ge ((hC h).trans ha))
  have h0 := excess_mass_read he hm hb 0
  have active (C : Set (WithTop ℝ≥0)) (r : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) (hr : r ∈ C) :
      timedReading C hm hb r μ = impulseTest (L φ) r μ := by
    change (if r ∈ C then impulseTest (L φ) r μ else 0) = _
    exact ite_eq_left hr
  have absent (C : Set (WithTop ℝ≥0)) (r : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) (hr : r ∉ C) :
      timedReading C hm hb r μ = 0 := by
    change (if r ∈ C then impulseTest (L φ) r μ else 0) = _
    exact ite_eq_right hr
  constructor
  · have hl (r : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) :
        timedReading (Iio s) hm hb r μ =
          if r < (s : WithTop ℝ≥0) then impulseTest (L φ) r μ else 0 := by
      by_cases h : r < (s : WithTop ℝ≥0)
      · rw [ite_eq_left h]
        exact active (Iio s) r μ h
      rw [ite_eq_right h]
      exact absent (Iio s) r μ h
    have h := (congrArg₂ (· + ·) h0 (key (Iio s) Iio_subset_Iic_self)).trans (add_add_add_comm _ _ _ _)
    simp only [hl] at h
    exact h
  · have hl (r : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) :
        timedReading (Iic s) hm hb r μ =
          if r ≤ (s : WithTop ℝ≥0) then impulseTest (L φ) r μ else 0 := by
      by_cases h : r ≤ (s : WithTop ℝ≥0)
      · rw [ite_eq_left h]
        exact active (Iic s) r μ h
      rw [ite_eq_right h]
      exact absent (Iic s) r μ h
    have h := (congrArg₂ (· + ·) h0 (key (Iic s) (Subset.refl _))).trans (add_add_add_comm _ _ _ _)
    simp only [hl] at h
    exact h

/-- Full-strip field equality in the measure of the Hilbert mild equation,
simultaneously valid for every smaller deterministic output horizon. -/
theorem split_insert_hilbert
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {n l : ℕ} {T : ℝ≥0} {I : Inserts F n} {J : Inserts F l} (ho : OrderedImpulses P T I J)
    {ξ ν : Ω → FiniteMeasure ℝ} (hi : ∀ᵐ ω ∂P, (ξ ω).toMeasure ≤ (ν ω).toMeasure) :
    let K := residualInserts I J
    let ρ := fun ω => measure_excess (ξ ω) (ν ω)
    ∀ s ≤ T, ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime s,
      beforeInput J (startFlow ν) impulseFlow ω p =
        beforeInput I (startFlow ξ) impulseFlow ω p +
        beforeInput K (startFlow ρ) impulseFlow ω p := by
  intro K ρ s hs
  filter_upwards [split_before_input ho hi] with ω hw
  unfold Clock.spaceTime
  filter_upwards [(Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict (Ioc (0 : ℝ) (s : ℝ))) (ν := (volume : Measure ℝ))).ae
      (ae_restrict_mem measurableSet_Ioc)] with p hp
  exact hw p ((Real.toNNReal_le_toNNReal hp.2).trans (by simpa using hs))

end SHEUnified.R2
