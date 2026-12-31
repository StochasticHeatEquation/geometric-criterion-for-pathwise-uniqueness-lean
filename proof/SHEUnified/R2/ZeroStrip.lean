import SHEUnified.R2.StablePair

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open scoped Unified.Conv

/-- Empty stochastic strip. The input may have mass at the endpoint, so
only the field equation is vacuous. -/
theorem zero_horizon_cap
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F)
    (A : Heat) (U : Set ℝ) (M : ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (G : Ω → ℝ × ℝ → ℝ) :
    HorizonCap D A 0 U M c 0 G := by
  refine ⟨measurable_const,?_,0,?_,?_⟩
  · exact ae_of_all _ fun _ => MemLp.zero'
  · have he : drive A 0 c 0 = 0 := by
      funext s ω y
      simp [drive]
    rw [he]
    refine ⟨fun _ => measurable_const,fun _ => continuous_const.isCadlag,fun i => ?_⟩
    have hz : Stable.markedSlice (fun ω s y => Tail.component Conv.basis
        (0 : ℝ≥0 → Ω → ℝ → Conv.Space) i s ω y) 0 0 (bandSet U (Ioc 0 M)) = 0 := by
      ext z
      simp [Stable.markedSlice,Tail.component,indicator]
    rw [hz]
    simpa only [Pi.zero_apply,inner_zero_right] using! (Stable.Compensated.zero D)
  · simp [Clock.spaceTime]

theorem zero_cap_formulas
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F)
    (U : Set ℝ) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (K : (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ) (Z : (ℝ → ℝ) → Ω → ℝ)
    {X : Ω → FiniteMeasure ℝ}
    (h : ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) →
      evaluate X φ =ᵐ[P] Z φ) :
    CapFormulas D 0 U c (fun _ => 0) (fun _ => X) K Z := by
  intro φ hm B hb i
  refine ⟨0,?_,?_⟩
  · have hz : markPart 0 U (Ioc 0 (i+1 : ℝ))
        (scalarRead (backward c (K φ)) 0) = 0 := by
      ext z
      simp [markPart]
    rw [hz]
    exact Stable.Compensated.zero D
  · filter_upwards [h φ hm B hb] with ω hω
    simpa [tailDrift] using hω

/-- Reduction at T=0 to a finite-measure calculation, without any
measurability or moment hypotheses on the endpoint representatives. -/
theorem stable_zero_from_measures
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (A : Option (ℝ × ℝ)) {c : ℝ≥0 → Ω → ℝ → ℝ} (pc : PredictableField F c)
    {ξ ν : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) (hν : Measurable[F 0] ν)
    (R Q : StableSources F 0) {X N : Ω → FiniteMeasure ℝ}
    (hx : ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) →
      evaluate X φ =ᵐ[P] givenStart A ξ R 0 φ)
    (hn : ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) →
      evaluate N φ =ᵐ[P] givenStart none ν Q 0 φ)
    (ho : ∀ᵐ ω ∂P, (X ω).toMeasure ≤ (N ω).toMeasure) :
    ∃ u v Y Z, StableEvolution D A 0 c u ξ R Y ∧ StableEvolution D none 0 c v ν Q Z ∧
      ∀ s ≤ 0, Ordered P 0 (Y s) (Z s) u v := by
  refine stable_pair_from_caps D hu hb A pc (L := 0) le_rfl (by simp [zero_box]) hξ hν R Q
    (H := fun _ => 0) (K := fun _ => 0) (fun i => zero_horizon_cap D _ _ _ _ _)
    (fun i => zero_horizon_cap D _ _ _ _ _) (fun _ => by simp [zero_box]) ?_
  intro s hs
  have es : s = 0 := le_antisymm hs bot_le
  subst s
  exact ⟨fun _ => X,fun _ => N,zero_cap_formulas D U c _ _ hx,
    zero_cap_formulas D U c _ _ hn,fun _ => ho⟩

end SHEUnified.R2
