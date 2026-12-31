import Unified.Theory10.Equation

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open Unified.Stable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M) {H G : Ω → ℝ≥0 × ℝ → ℝ}
    {I J : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
include hu in
theorem lift_tests (a : Index) (h : testPred F H) (k : testPred F G)
    (he : ∀ᵐ ω ∂P, H ω =ᵐ[timeSpace.restrict (Ioc 0 T ×ˢ U)] G ω) (M : ℝ) :
    markPart T U (Ioc 0 M) H =ᵐ[P.prod (intensity a)] markPart T U (Ioc 0 M) G := by
  have hx := (part_pred (T := T) hu (show MeasurableSet (Ioc 0 M) from measurableSet_Ioc) h).measurable
  have hy := (part_pred (T := T) hu (show MeasurableSet (Ioc 0 M) from measurableSet_Ioc) k).measurable
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hx hy)).mpr ?_
  filter_upwards [he] with ω hw
  have he' := (ae_restrict_iff' (measurableSet_Ioc.prod hu)).mp hw
  unfold intensity
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (hx.comp measurable_prodMk_left) (hy.comp measurable_prodMk_left))).mpr ?_
  unfold timeSpace at he'
  filter_upwards [Measure.ae_ae_of_ae_prod he'] with r hr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := marks a)).ae hr] with p hp
  change markPart T U (Ioc 0 M) H (ω,r,p) = markPart T U (Ioc 0 M) G (ω,r,p)
  unfold markPart
  by_cases hs : (r,p) ∈ Ioc 0 T ×ˢ U ×ˢ Ioc 0 M
  · have eq : H ω (r,p.1) = G ω (r,p.1) := hp ⟨hs.1,hs.2.1⟩
    rw [indicator_of_mem hs,indicator_of_mem hs]
    exact congrArg (p.2 * ·) eq
  rw [indicator_of_notMem hs,indicator_of_notMem hs]

variable [F.IsRightContinuous]

include hu hb hm in
theorem cap_congr (h : testPred F H) (hf : testSquare P T U H)
    (k : testPred F G) (kg : testSquare P T U G)
    (he : ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm),
      H ω =ᵐ[timeSpace.restrict (Ioc 0 T ×ˢ U)] G ω) :
    capEval D hu hb hm h hf =ᵐ[capMeasure D (upperBand a T hu hb hm)]
      capEval D hu hb hm k kg := by
  let L := (small_local hu hm h hf a).some
  let K := (small_local hu hm k kg a).some
  let B := upperBand a T hu hb hm
  have hp : MarkedPredictable F (markPart T U (Ioc 0 M) H) := part_pred hu measurableSet_Ioc h
  have kp : MarkedPredictable F (markPart T U (Ioc 0 M) G) := part_pred hu measurableSet_Ioc k
  have hs := part_retained hu hb hm a T H
  have ks := part_retained hu hb hm a T G
  exact (localized_switch D B hp hs L T).symm.trans
    ((local_congr D B hp hs kp ks L K T ((lift_tests hu a h k he M).mono
      (fun _ hw _ => hw))).trans (localized_switch D B kp ks K T))

variable [F.IsComplete P]

include hu hb hm in
theorem terminal_agreement (h : testPred F H) (hf : testSquare P T U H)
    (k : testPred F G) (kg : testSquare P T U G) (hr : M ≤ R)
    (hi : Compensated D (markPart T U (Ioc 0 M) H) I)
    (hj : Compensated D (markPart T U (Ioc 0 R) G) J)
    {X Y A : Ω → ℝ}
    (hx : ∀ᵐ ω ∂P, X ω = A ω + I T ω - tailDrift a T U M H ω)
    (hy : ∀ᵐ ω ∂P, Y ω = A ω + J T ω - tailDrift a T U R G ω)
    (he : ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm),
      H ω =ᵐ[timeSpace.restrict (Ioc 0 T ×ˢ U)] G ω) :
    X =ᵐ[capMeasure D (upperBand a T hu hb hm)] Y := by
  filter_upwards [mild_switch D hu hb hm h hf le_rfl hi hx,
    mild_switch D hu hb hm k kg hr hj hy,cap_congr D hu hb hm h hf k kg he,he]
    with ω hX hY hI hH
  rw [hX,hY,hI,tailDrift,tailDrift,integral_congr_ae hH]

include hu hb hm in
theorem full_switch (h : testPred F H) (hf : testSquare P T U H)
    (hj : Compensated D (markPart T U (Ioi 0) H) J) :
    ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm),
      J T ω = capEval D hu hb hm h hf ω - tailDrift a T U M H ω := by
  let L := (small_local hu hm h hf a).some
  have hk : MarkedPredictable F (markPart T U (Ioc 0 M) H) := part_pred hu measurableSet_Ioc h
  have hi := (D.integral_spec L.cost_finite hk).compensated hk L.cost_finite
  let B := upperBand a T hu hb hm
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D B)
  have hw : ∀ᵐ ω ∂capMeasure D B, ω ∈ absent D B := ae_cond_mem (μ := P) (absent_meas D B)
  have e := hj.isIntegral.unique (add_back D hu hb hm h hf hi)
  filter_upwards [hw,hac.ae_le e,hac.ae_le (tail_value D hu hb hm hf),
    cap_evaluation D hu hb hm h hf le_rfl hi] with ω hn he ht heq
  refine (he T).trans ?_
  simpa only [Pi.add_apply,ht hn,sub_eq_add_neg] using heq

end Unified.Theory10
#print axioms Unified.Theory10.terminal_agreement
#print axioms Unified.Theory10.full_switch
