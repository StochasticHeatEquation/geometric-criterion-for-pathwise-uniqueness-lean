import SHEUnified.R2.FiniteSource

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Tail
open scoped Unified.Conv

/-- The field stabilizes over the full strip on each good sample.
For the states the good samples can depend on the fixed time. -/
def Stabilizes
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) (T : ℝ≥0)
    (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ)
    (u : ℝ≥0 → Ω → ℝ → ℝ) (Y : ℝ≥0 → Ω → FiniteMeasure ℝ) : Prop :=
  (∀ᵐ ω ∂P, ∀ᶠ i in atTop, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = H i p.1 ω p.2) ∧
  ∀ s ≤ T, ∀ᵐ ω ∂P, ∀ᶠ i in atTop, Y s ω = X s i ω

theorem removal_stabilizes
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {A : Heat} {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ}
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {G : Ω → ℝ × ℝ → ℝ} {K : ℝ≥0 → (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ}
    {Z : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}
    (h : StableRemoval D hu hb A T c H X G K Z) :
    Stabilizes P T H X (patch (capTime D hu hb) H) (stateProcess (capTime D hu hb) T X) := by
  obtain ⟨_,_,_,_,ho,_,_,hs,_⟩ := h
  refine ⟨?_,fun s ht => (hs s ht).2.1⟩
  filter_upwards [ho,cover_time D hu hb T] with ω he hc
  filter_upwards [hc] with i hi
  filter_upwards [he,ae_restrict_mem (μ := timeSpace)
    (measurableSet_Ioc.prod (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)))]
    with p hp ht
  exact hp i ((WithTop.coe_le_coe.mpr ht.1.2).trans hi.le)

/-- Passing the given domination through the patches does not require
the omitted-mark times of two systems to coincide. -/
theorem inherited_domination
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0}
    {H H' : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X X' : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {u v : ℝ≥0 → Ω → ℝ → ℝ} {Y N : ℝ≥0 → Ω → FiniteMeasure ℝ}
    (h : Stabilizes P T H X u Y) (h' : Stabilizes P T H' X' v N)
    (hf : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, H i p.1 ω p.2 ≤ H' i p.1 ω p.2)
    (hx : ∀ s ≤ T, ∀ i, ∀ᵐ ω ∂P, (X s i ω).toMeasure ≤ (X' s i ω).toMeasure) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 ≤ v p.1 ω p.2) ∧
    ∀ s ≤ T, ∀ᵐ ω ∂P, (Y s ω).toMeasure ≤ (N s ω).toMeasure := by
  constructor
  · filter_upwards [h.1,h'.1,ae_all_iff.mpr hf] with ω hu hv hab
    obtain ⟨i,hi,hj⟩ := (hu.and hv).exists
    filter_upwards [hi,hj,hab i] with p h1 h2 h3
    rwa [h1,h2]
  intro s hs
  filter_upwards [h.2 s hs,h'.2 s hs,ae_all_iff.mpr (hx s hs)] with ω hy hn hle
  obtain ⟨i,hi,hj⟩ := (hy.and hn).exists
  rw [hi,hj]
  exact hle i

theorem state_same_on_prefix
    {Ω : Type*} (σ : ℕ → Ω → WithTop ℝ≥0) {S T s : ℝ≥0}
    (hs : s ≤ S) (hS : S ≤ T) (X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ) :
    stateProcess σ S X s = stateProcess σ T X s := by
  simp only [stateProcess,min_eq_left hs,min_eq_left (hs.trans hS)]

theorem horizon_cap_prefix
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {A : Heat} (hA : RestrictsHeat A)
    {S T : ℝ≥0} (hS : S ≤ T) {c u : ℝ≥0 → Ω → ℝ → ℝ} {L M : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {G : Ω → ℝ × ℝ → ℝ} (h : HorizonCap D A T U M c u G) :
    HorizonCap D A S U M c u G := by
  obtain ⟨d,hd,he,_⟩ := bounded_coefficient_version hu pc hL hbound
  have hc := restrict_cap D A (cap_horizon_transport D hu hb hA pc hd he h) hS
  obtain ⟨hp,hf,X,hx,ex⟩ := (horizon_cap_iff D hu hb hA hd).mpr hc
  have e := same_coefficient_symm (same_coefficient_prefix he hS)
  refine ⟨hp,hf,X,same_jump_version D hu hu measurableSet_Ioc
    (fun _ h => h.1) hd.pred pc hp e hx,?_⟩
  filter_upwards [ex,same_drift_version a hu hu A e u M] with ω hw eq
  rw [← eq]
  exact hw

theorem removal_on_prefix
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {A : Heat} (hA : RestrictsHeat A)
    {T : ℝ≥0} {c : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ}
    (pc : PredictableField F c) (hL : 0 ≤ L)
    (hbound : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ c p.1 ω p.2 ∧ c p.1 ω p.2 ≤ L ∧ (p.2 ∉ U → c p.1 ω p.2 = 0))
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {X : ℝ≥0 → ℕ → Ω → FiniteMeasure ℝ}
    {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) (R : MildSource F P T)
    {G : Ω → ℝ × ℝ → ℝ} {K : ℝ≥0 → (ℝ → ℝ) → ℝ≥0 × ℝ → ℝ}
    (hk : ∀ s φ, Measurable φ → Measurable (K s φ))
    (hK : ∀ s φ, Measurable φ → ∀ B : ℝ, (∀ x, ‖φ x‖ ≤ B) → ∀ p, ‖K s φ p‖ ≤ B)
    (h : ∀ i : ℕ, HorizonCap D A T U (i+1 : ℝ) c (H i) G)
    (hx : ∀ s ≤ T, CapFormulas D s U c H (X s) (K s)
      (fun φ => sourceValue ξ s (K s φ) R)) :
    ∀ S ≤ T, StableRemoval D hu hb A S c H X G K
      (fun s φ => sourceValue ξ s (K s φ) R) := by
  intro S hS
  have h' (i : ℕ) := horizon_cap_prefix D hu hb hA hS pc hL hbound (h i)
  have hB' := hbound.mono fun _ e => ae_mono (box_mono hS univ) e
  apply stable_removal_from_caps D hu hb hA pc hL hB' hk h' (fun s hs => hx s (hs.trans hS))
  intro d hd hh hhx
  apply assemble_removal D hu hb A hd
  intro s hs
  apply realize D hu hb A hd hh _ (hhx s hs)
  intro φ hm B hB
  exact readings D hu hb A hd hs hh (hk s φ hm) (hK s φ hm B hB)
    (source_value_measurable (hs.trans hS) hξ (hk s φ hm) (hK s φ hm B hB) R)

end SHEUnified.R2

