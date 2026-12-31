import SHEUnified.R2.StableLinearCapRemoval
import Unified.RenewPRMBase

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable
open scoped Unified.Conv

/-- A null difference of predictable fields cannot be seen by an atom,
even one coincident with a random insertion time. -/
theorem predictable_equal_at_atoms
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0}
    {u v : ℝ≥0 → Ω → ℝ → ℝ}
    (hu : PredictableField F u) (hv : PredictableField F v)
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2) :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
      u p.1 ω p.2.1 = v p.1 ω p.2.1 := by
  let E : Set (Ω × Point) := {z | z.2.1 ∈ Ioc 0 T ∧
    u z.2.1 z.1 z.2.2.1 ≠ v z.2.1 z.1 z.2.2.1}
  have hpred : Shift.predSet F E := by
    letI : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.1.1) :=
      (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
    have hf : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => (p.1,p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h1 : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
    have h2 : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := hv
    exact (ht measurableSet_Ioc).inter (measurableSet_eq_fun (h1.comp hf) (h2.comp hf)).compl
  have hnot : ∀ᵐ z ∂P.prod (intensity a), z ∉ E := by
    refine (Measure.ae_prod_iff_ae_ae hpred.meas.compl).mpr ?_
    filter_upwards [he] with ω hw
    have hw' := (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp hw
    unfold intensity
    refine (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hpred.meas.compl)).mpr ?_
    unfold timeSpace at hw'
    filter_upwards [Measure.ae_ae_of_ae_prod hw'] with t ht
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := marks a)).ae ht] with p hp
    exact fun h => h.2 (hp ⟨h.1,mem_univ _⟩)
  have hzero : (P.prod (intensity a)) E = 0 :=
    measure_mono_null (show E ⊆ {z | ¬ z ∉ E} from fun _ h hn => hn h) (ae_iff.mp hnot)
  obtain ⟨hm,hi⟩ := Shift.count_lift D hpred
  filter_upwards [(lintegral_eq_zero_iff' hm).mp (hi.trans hzero)] with ω hw p hp ht
  by_contra hne
  exact hp (measure_mono_null (singleton_subset_iff.mpr
    (show p ∈ Prod.mk ω ⁻¹' E from ⟨ht,hne⟩)) hw)

theorem stopped_equal_at_atoms
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0}
    {u v : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
    (hu : PredictableField F u) (hv : PredictableField F v) (hτ : IsStoppingTime F τ)
    (he : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, (p.1 : WithTop ℝ≥0) ≤ τ ω →
      u p.1 ω p.2 = v p.1 ω p.2) :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T →
      (p.1 : WithTop ℝ≥0) ≤ τ ω → u p.1 ω p.2.1 = v p.1 ω p.2.1 := by
  have h : ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      stopField τ u p.1 ω p.2 = stopField τ v p.1 ω p.2 := by
    filter_upwards [he] with ω hw
    filter_upwards [hw] with p hp
    unfold stopField
    split
    · next h => exact hp h.2
    rfl
  filter_upwards [predictable_equal_at_atoms D (hu.stopField hτ) (hv.stopField hτ) h]
    with ω hw p hp ht he'
  simpa only [stopField,ite_eq_left (And.intro ht.1 he')] using hw p hp ht

/-- Simultaneous over all actual atoms and all caps, including the atom
which itself closes the predictable strip. No conditioning on a future
insertion event is used. -/
theorem stable_patch_at_atoms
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
    let σ := capTime D hu hb
    let u := patch σ H
    StableLinearCapRemoval D hu hb A T c ξ R H X ∧
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → p.1 ∈ Ioc 0 T → ∀ i,
      (p.1 : WithTop ℝ≥0) ≤ σ i ω → u p.1 ω p.2.1 = H i p.1 ω p.2.1 := by
  have main := stable_linear_cap_removal D hu hb A pc hL hbound hξ R h hx
  refine ⟨main,?_⟩
  have hp := main.2.1
  have ho := main.2.2.2.2.2.2.1
  have e (i : ℕ) := stopped_equal_at_atoms D hp (h i).1
    (first_stopping D hu hb (by positivity : 0 < (i:ℝ)+1))
    (T := T) (ho.mono fun _ hw => hw.mono fun _ hq => hq i)
  filter_upwards [ae_all_iff.mpr e] with ω hw p hmark ht i using hw i p hmark ht

end SHEUnified.R2

