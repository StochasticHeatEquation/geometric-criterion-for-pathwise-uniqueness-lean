import SHEUnified.R2.StableSources
import SHEUnified.R2.AdaptedSource
import SHEUnified.R2.CapInheritance

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open Unified.Theory07.Killing (Wiener)
open scoped Unified.Conv

theorem given_value_measurable
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {T s : ℝ≥0} (hs : s ≤ T)
    {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) {f : ℝ≥0 × ℝ → ℝ}
    (hf : Measurable f) (R : StableSources F T) :
    Measurable[F s] (givenValue ξ s f R) := by
  induction R with
  | empty => exact start_meas s hξ hf
  | density R q hm hk ih => exact ih.add (adapted_source_value (P := P) hs hm hk hf)
  | inserted R I ih => exact ih.add (impulse_meas I hf s)

theorem stable_test_measurable
    (A : Option (ℝ × ℝ)) (s : ℝ≥0) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    Measurable (stableTest A s φ) := by
  cases A with
  | none => exact heatTest_meas s hφ
  | some I => exact (openInterval I).test_meas Wiener s hφ

/-- R is the original source on [0,T]. Its restriction is used literally.
No later choice of caps changes the field or the time-s state. -/
theorem canonical_removal_on_prefix
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (A : Option (ℝ × ℝ)) {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) (R : StableSources F T)
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    (h : ∀ i : ℕ, HorizonCap D (stableHeat A) T U (i+1 : ℝ) c (H i) (givenField A ξ R))
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) (stableTest A s) (givenStart A ξ R s)) :
    ∀ S ≤ T, StableRemoval D hu hb (stableHeat A) S c H X
      (givenField A ξ R) (stableTest A) (givenStart A ξ R) := by
  intro S hS
  have hA : RestrictsHeat (stableHeat A) := stable_heat_restricts A
  have h' (i : ℕ) := horizon_cap_prefix D hu hb hA hS pc hL hbound (h i)
  have hB' := hbound.mono fun _ e => ae_mono (box_mono hS univ) e
  apply stable_removal_from_caps D hu hb hA pc hL hB' (stable_test_measurable A)
    h' (fun s hs => hx s (hs.trans hS))
  intro d hd hh hhx
  apply assemble_removal D hu hb (stableHeat A) hd
  intro s hs
  apply realize D hu hb (stableHeat A) hd hh _ (hhx s hs)
  intro φ hm B hB
  obtain ⟨hk,hkB⟩ := stable_test_bound A s hm hB
  exact readings D hu hb (stableHeat A) hd hs hh hk hkB
    (given_value_measurable (P := P) (hs.trans hS) hξ hk R)

/-- The explicit full evolution on the original driver. State equalities
are almost sure at each fixed time. Uniqueness even allows the other
solution to end before T. No common exceptional set over all times,
state-path regularity or existence of the capped data is asserted. -/
def StableLinearCapRemoval
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (A : Option (ℝ × ℝ)) (T : ℝ≥0) (c : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ : Ω → FiniteMeasure ℝ) (R : StableSources F T)
    (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ) : Prop :=
  let σ := capTime D hu hb
  let u := patch σ H
  let Y := stateProcess σ T X
  let G := givenField A ξ R
  let K := stableTest A
  let Z := givenStart A ξ R
  Adapted F Y ∧ PredictableField F u ∧ Square P T univ u ∧
  Full D (stableHeat A) T univ c u G ∧
  Stabilizes P T H X u Y ∧
  (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, p.2 ∉ spatialDomain A → u p.1 ω p.2 = 0) ∧
  (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, ∀ i, (p.1 : WithTop ℝ≥0) ≤ σ i ω →
    u p.1 ω p.2 = H i p.1 ω p.2) ∧
  (∀ s ≤ T,
    FullFormulas D s univ c u (Y s) (K s) (Z s) ∧
    (∀ᵐ ω ∂P, ∀ i, (s : WithTop ℝ≥0) < σ i ω → Y s ω = X s i ω) ∧
    (∀ᵐ ω ∂P, ∀ᵐ x ∂(Y s ω).toMeasure, x ∈ spatialDomain A) ∧
    (∀ ω, 0 ≤ (Y s ω).toMeasure)) ∧
  (∀ S ≤ T, ∀ w, HorizonFull D (stableHeat A) S univ c w G →
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box S univ, u p.1 ω p.2 = w p.1 ω p.2) ∧
    ∀ s ≤ S, ∀ N, FullFormulas D s univ c w N (K s) (Z s) → Y s =ᵐ[P] N) ∧
  ((∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ H i p.1 ω p.2) →
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ u p.1 ω p.2) ∧
  (∀ (H' : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (X' : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ),
    (∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ H i p.1 ω p.2 ∧ H i p.1 ω p.2 ≤ H' i p.1 ω p.2) →
    (∀ s ≤ T, ∀ i, ∀ᵐ ω ∂P, (X s i ω).toMeasure ≤ (X' s i ω).toMeasure) →
    ∀ s ≤ T, Ordered P T (Y s) (stateProcess σ T X' s) u (patch σ H')) ∧
  ∀ H' X' v N, Stabilizes P T H' X' v N →
    (∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, H i p.1 ω p.2 ≤ H' i p.1 ω p.2) →
    (∀ s ≤ T, ∀ i, ∀ᵐ ω ∂P, (X s i ω).toMeasure ≤ (X' s i ω).toMeasure) →
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 ≤ v p.1 ω p.2) ∧
    ∀ s ≤ T, ∀ᵐ ω ∂P, (Y s ω).toMeasure ≤ (N s ω).toMeasure

/-- Stable linear cap removal, for every horizon and every positive integer
cap i+1. The capped equations and all deterministic-time pairings are the
given data. The full equations have all positive marks and no potential. -/
theorem stable_linear_cap_removal
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (A : Option (ℝ × ℝ)) {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) (R : StableSources F T)
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    (h : ∀ i : ℕ, HorizonCap D (stableHeat A) T U (i+1 : ℝ) c (H i) (givenField A ξ R))
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) (stableTest A s) (givenStart A ξ R s)) :
    StableLinearCapRemoval D hu hb A T c ξ R H X := by
  have hr := canonical_removal_on_prefix D hu hb A pc hL hbound hξ R h hx
  have hlim := removal_stabilizes D hu hb (hr T le_rfl)
  obtain ⟨had,hp,hf,hw,ho,_,hn,ht,hord⟩ := hr T le_rfl
  have hfield := full_stable_field_in_domain D hu hb A ξ R pc hL hbound
    (u := patch (capTime D hu hb) H) ⟨hp,hf,hw.2.2 T le_rfl⟩
  have hy := stable_state_in_domain D hu hb A ξ R hx
  refine ⟨had,hp,hf,hw,hlim,hfield,ho,?_,?_,hn,hord,?_⟩
  · intro s hs
    exact ⟨(ht s hs).2.2.1,(ht s hs).1,hy s hs,fun _ => bot_le⟩
  · intro S hS w hsol
    obtain ⟨_,_,_,_,_,hu',_,ht',_⟩ := hr S hS
    refine ⟨hu' w hsol,?_⟩
    intro s hs N hN
    have e := (ht' s hs).2.2.2 w N hsol hN
    rw [state_same_on_prefix (capTime D hu hb) hs hS X] at e
    exact e
  intro H' X' v N hlim' hfields hmeasures
  exact inherited_domination hlim hlim' hfields hmeasures

end SHEUnified.R2

