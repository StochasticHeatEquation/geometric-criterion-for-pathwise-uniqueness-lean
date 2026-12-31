import Unified.Theory10.InsertRelease
import Unified.Theory10.StateTransfer

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified.Theory10

/-- The exceptional set in the sample space is fixed before extracting
any further subsequence on the time-space strip. -/
theorem strip_subsequence
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}
    {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {u : ℝ≥0 → Ω → ℝ → ℝ}
    (hh : FieldLimit F P T H u)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P,
      TendstoInMeasure (box T univ) (fun j => vecTest (H (s (k j))) ω) atTop
        (vecTest u ω) := by
  obtain ⟨k,hk,he⟩ := (hh.gap.comp hs).exists_seq_tendsto_ae
  refine ⟨k,hk,?_⟩
  filter_upwards [he,hh.finite,ae_all_iff.mpr hh.sq] with ω hω hu hH
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  have h := (ENNReal.continuous_ofReal.tendsto _).comp hω
  rw [Pi.zero_apply,ENNReal.ofReal_zero] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  exact ENNReal.ofReal_toReal ((hH (s (k j))).sub hu).eLpNorm_lt_top.ne

/-- Only sufficiently late indices need to lie inside the upper cutoff.
No domination or integrability in the sample variable is needed. -/
theorem band_field_order
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}
    {H K : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {u v : ℝ≥0 → Ω → ℝ → ℝ}
    (hh : FieldLimit F P T H u) (hk : FieldLimit F P T K v)
    (ho : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ H j p.1 ω p.2 ∧ H j p.1 ω p.2 ≤ K j p.1 ω p.2) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ u p.1 ω p.2 ∧ u p.1 ω p.2 ≤ v p.1 ω p.2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ho
  let s : ℕ → ℕ := fun j => j + N
  have hs : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j N) tendsto_id
  obtain ⟨f,hf,hu⟩ := strip_subsequence hh hs
  obtain ⟨g,hg,hv⟩ := strip_subsequence hk (hs.comp hf.tendsto_atTop)
  filter_upwards [hu,hv,ae_all_iff.mpr (fun j => hN (s j) (Nat.le_add_left N j))]
    with ω h1 h2 h3
  have h4 : TendstoInMeasure (box T univ)
      (fun j => vecTest (H (s (f (g j)))) ω) atTop (vecTest u ω) := by
    exact h1.comp hg.tendsto_atTop
  exact ordered_limits h4 h2 (fun j => h3 (f (g j)))

/-- Release both source budgets on the full strip, then pass to the
lower-cutoff limit. This step does not assert anything about atoms at T. -/
theorem matched_band_order
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {n : ℕ} {I : Inserts F n}
    {H K : ℕ → ℝ≥0 → Ω → ℝ → ℝ} {u v : ℝ≥0 → Ω → ℝ → ℝ}
    {b d : ℕ → ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    (hh : FieldLimit F P T H u) (hk : FieldLimit F P T K v)
    (hb : Matched P F T I H b) (hd : Matched P F T I K d)
    (ho : ∀ᶠ j in atTop, ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      0 ≤ b k j p.1 ω p.2 ∧ b k j p.1 ω p.2 ≤ d k j p.1 ω p.2) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, 0 ≤ u p.1 ω p.2 ∧ u p.1 ω p.2 ≤ v p.1 ω p.2 := by
  apply band_field_order hh hk
  filter_upwards [ho] with j hj
  filter_upwards [ae_all_iff.mpr hj,ae_all_iff.mpr fun k => hb.eq k j,
    ae_all_iff.mpr fun k => hd.eq k j] with ω hw h1 h2
  obtain ⟨k,hk'⟩ := (I.eventually_same ω).exists
  filter_upwards [hw k,h1 k,h2 k] with p hp hp1 hp2
  have ht : (p.1 : WithTop ℝ≥0) ≤ I.hit k ω := by rw [hk'.2]; exact le_top
  rw [← hp1 ht,← hp2 ht]
  exact hp

/-- The state order comes from the measures recovered using a countable
ring. It is independent of the strip a.e. order at the observation time. -/
theorem inserted_patch_order
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Unified.Stable.Index} (D : Unified.Stable.MarkedPRM a P F)
    {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {T S : ℝ≥0} {n : ℕ} {I : Inserts F n}
    {V : Unified.Theory10.Window} {X N : ℕ → Ω → FiniteMeasure ℝ}
    {H K : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    (hs : V.Supported P X N (capTime D hu hb) S)
    (ho : ∀ i : ℕ, ∃ h h' : ℕ → ℝ≥0 → Ω → ℝ → ℝ,
      ∃ b d : ℕ → ℕ → ℝ≥0 → Ω → ℝ → ℝ,
      FieldLimit F P T h (H i) ∧ FieldLimit F P T h' (K i) ∧
      Matched P F T I h b ∧ Matched P F T I h' d ∧
      ∀ᶠ j in atTop, ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
        0 ≤ b k j p.1 ω p.2 ∧ b k j p.1 ω p.2 ≤ d k j p.1 ω p.2) :
    Ordered P T (stateAt (capTime D hu hb) S X) (stateAt (capTime D hu hb) S N)
      (patch (capTime D hu hb) H) (patch (capTime D hu hb) K) := by
  refine patch_order D hu hb (fun i => hs.1.mono fun _ h _ => (h i).1) ?_
  intro i
  obtain ⟨h,h',b,d,hh,hk,hl,hr,hj⟩ := ho i
  filter_upwards [matched_band_order hh hk hl hr hj] with ω hw
  exact hw.mono fun _ hp _ => hp

end SHEUnified.R2
