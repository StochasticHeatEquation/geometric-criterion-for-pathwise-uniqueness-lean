import Unified.Theory10.Estimate

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}

variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}

include hu hb hm hc in
theorem agree_under (hx : Under D (capMeasure D (upperBand a T hu hb hm)) A T c u G)
    (hy : Under D (capMeasure D (upperBand a T hu hb hm)) A T c v G) :
    ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm),
      ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2 := by
  let Q := capMeasure D (upperBand a T hu hb hm)
  have hz (n : ℕ) : ∀ᵐ ω ∂Q, ∀ᵐ p ∂box T univ,
      vecTest (stopField (pairStop u v n) (u-v)) ω p = 0 :=
    windows hu A hc ((sub_pred hx.1 hy.1).stopField (pair_stop hx.1 hy.1 n))
      (show 2 * (n : ℝ≥0∞) + 2 * (n : ℝ≥0∞) ≠ ∞ by finiteness)
      (capCost_fin hb hm a T) (pair_bound hx.1 hy.1 n)
      (fun S hS => stopped_under D hu hb hm A hc hx hy n hS)
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D (upperBand a T hu hb hm))
  filter_upwards [ae_all_iff.mpr hz,hac.ae_le (pair_cover hx.1 hy.1 hx.2.1 hy.2.1)] with ω hw he
  obtain ⟨n,hn⟩ := he
  filter_upwards [hw n,ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp ht
  have hs : 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ pairStop u v n ω :=
    ⟨ht.1.1,(WithTop.coe_le_coe.mpr ht.1.2).trans hn⟩
  simpa only [vecTest,stopField,ite_eq_left hs,Pi.sub_apply,sub_eq_zero] using hp

include hu hb hm hc in
theorem field_agreement (hr : M ≤ R) (hx : Capped D A T U M c u G)
    (hy : Capped D A T U R c v G) :
    ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm),
      ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2 :=
  agree_under D hu hb hm A hc (cap_under D hu hb hm A hc le_rfl hx)
    (cap_under D hu hb hm A hc hr hy)

include hu hb hm hc in
theorem field_before (hr : M ≤ R) (hx : Capped D A T U M c u G)
    (hy : Capped D A T U R c v G) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < firstMark D hu hb hm ω →
      ∀ᵐ p ∂box T univ, u p.1 ω p.2 = v p.1 ω p.2 := by
  let B := upperBand a T hu hb hm
  have hac : P.restrict (absent D B) ≪ capMeasure D B :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
  have he := (ae_restrict_iff' (absent_meas D B)).mp
    (hac.ae_le (field_agreement D hu hb hm A hc hr hx hy))
  filter_upwards [he] with ω hw using fun ht => hw (no_mark_of_lt D hu hb hm ht)

include hu hb hm hc in
theorem test_agreement {E : Type*} (hr : M ≤ R) (hx : Capped D A T U M c u G)
    (hy : Capped D A T U R c v G) (B : Ω → ℝ≥0 × ℝ → ℝ → E) :
    ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm),
      (fun p => B ω p (u p.1 ω p.2)) =ᵐ[box T U] (fun p => B ω p (v p.1 ω p.2)) := by
  have hl : box T U ≤ box T univ := Measure.restrict_mono_set _
    (show Ioc 0 T ×ˢ U ⊆ Ioc 0 T ×ˢ (univ : Set ℝ) from fun _ h => ⟨h.1,trivial⟩)
  filter_upwards [field_agreement D hu hb hm A hc hr hx hy] with ω hw
  filter_upwards [(Measure.absolutelyContinuous_of_le hl).ae_le hw] with p hp using
    congrArg (B ω p) hp

end Unified.Theory10
#print axioms Unified.Theory10.field_agreement
