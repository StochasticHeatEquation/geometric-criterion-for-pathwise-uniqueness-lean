import SHEUnified.R2.CausalEstimate

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Stable Unified.Tail Unified.Theory10
open Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv

theorem causal_under
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0} {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U) {M : ℝ} (hm : 0 < M)
    (A : Heat) {c u v : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (hc : Multiplier F U c L)
    {G H : Ω → ℝ × ℝ → ℝ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (hx : Under D (capMeasure D (upperBand a T hu hb hm)) A T c u G)
    (hy : Under D (capMeasure D (upperBand a T hu hb hm)) A T c v H)
    (hg : ∀ S ≤ T, ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
      G ω p = H ω p) :
    ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm), ∀ᵐ p ∂box T univ,
      (p.1 : WithTop ℝ≥0) ≤ τ ω → u p.1 ω p.2 = v p.1 ω p.2 := by
  let Q := capMeasure D (upperBand a T hu hb hm)
  have hz (n : ℕ) : ∀ᵐ ω ∂Q, ∀ᵐ p ∂box T univ,
      vecTest (stopField (pairStop u v n ⊓ τ) (u-v)) ω p = 0 := by
    have ht : IsStoppingTime F (pairStop u v n ⊓ τ) := (pair_stop hx.1 hy.1 n).min hτ
    exact windows hu A hc ((sub_pred hx.1 hy.1).stopField ht)
      (show 2 * (n : ℝ≥0∞) + 2 * (n : ℝ≥0∞) ≠ ∞ by finiteness)
      (capCost_fin hb hm a T)
      (fun S ω => (extra_stop_power (pairStop u v n) τ (u-v) S ω).trans
        (pair_bound hx.1 hy.1 n S ω))
      (fun S hS => causal_stopped_estimate D hu hb hm A hc hτ hx hy (hg S hS) n hS)
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D (upperBand a T hu hb hm))
  filter_upwards [ae_all_iff.mpr hz,hac.ae_le (pair_cover hx.1 hy.1 hx.2.1 hy.2.1)] with ω hw he
  obtain ⟨n,hn⟩ := he
  filter_upwards [hw n,ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp ht hle
  have hs : 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ (pairStop u v n ⊓ τ) ω :=
    ⟨ht.1.1,le_inf ((WithTop.coe_le_coe.mpr ht.1.2).trans hn) hle⟩
  simpa only [vecTest,stopField,ite_eq_left hs,Pi.sub_apply,sub_eq_zero] using hp

theorem causal_full
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) {T : ℝ≥0} {U : Set ℝ}
    (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    (A : Heat) {c u v : ℝ≥0 → Ω → ℝ → ℝ} {L : ℝ} (hc : Multiplier F U c L)
    {G H : Ω → ℝ × ℝ → ℝ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (hx : Full D A T U c u G) (hy : Full D A T U c v H)
    (hg : ∀ S ≤ T, ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, (p.1.toNNReal : WithTop ℝ≥0) ≤ τ ω →
      G ω p = H ω p) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      (p.1 : WithTop ℝ≥0) ≤ τ ω → u p.1 ω p.2 = v p.1 ω p.2 := by
  have aux (i : ℕ) : ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < capTime D hu hb i ω →
      ∀ᵐ p ∂box T univ, (p.1 : WithTop ℝ≥0) ≤ τ ω → u p.1 ω p.2 = v p.1 ω p.2 := by
    have hi : 0 < (i:ℝ) + 1 := by positivity
    let B := upperBand a T hu hb hi
    have hac : P.restrict (absent D B) ≪ capMeasure D B :=
      Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
    have he := causal_under D hu hb hi A hc hτ (full_under D hu hb hi A hc hx)
      (full_under D hu hb hi A hc hy) hg
    filter_upwards [(ae_restrict_iff' (absent_meas D B)).mp (hac.ae_le he)] with ω hw
    exact fun ht => hw (no_mark_of_lt D hu hb hi ht)
  filter_upwards [cover_time D hu hb T,ae_all_iff.mpr aux] with ω hw he
  obtain ⟨i,hi⟩ := hw.exists
  exact he i hi

end SHEUnified.R2

