import Unified.Theory10.Terminal

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open Unified.Stable

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M) {H : Ω → ℝ≥0 × ℝ → ℝ}
    {I J : ℝ≥0 → Ω → ℝ}

include hu hb hm in
theorem tail_path (hf : testSquare P T U H) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ω ∈ absent D (upperBand a t hu hb hm) →
      D.value (markPart T U (Ioi M) H) t ω = -tailDrift a t U M H ω := by
  let B := upperBand a T hu hb hm
  filter_upwards [hf] with ω hw
  intro t ht hn
  let C := upperBand a t hu hb hm
  have he : {p : Point | p.1 ≤ t} ∩ B.carrier = C.carrier := by
    ext p
    exact ⟨fun h => ⟨⟨h.2.1.1,h.1⟩,h.2.2⟩,
      fun h => ⟨h.1.2,⟨h.1.1,h.1.2.trans ht⟩,h.2⟩⟩
  have hzero : (D.N ω).restrict C.carrier = 0 := Measure.restrict_eq_zero.mpr hn
  have hi : MemLp (H ω) 2 (timeSpace.restrict (Ioc 0 t ×ˢ U)) :=
    hw.mono_measure (Measure.restrict_mono_set timeSpace (show Ioc 0 t ×ˢ U ⊆ Ioc 0 T ×ˢ U
      from fun _ h => ⟨⟨h.1.1,h.1.2.trans ht⟩,h.2⟩))
  change (∫ p in {p : Point | p.1 ≤ t},
    B.carrier.indicator (fun q : Point => q.2.2 * H ω (q.1,q.2.1)) p ∂D.N ω) -
    (∫ p in {p : Point | p.1 ≤ t},
    B.carrier.indicator (fun q : Point => q.2.2 * H ω (q.1,q.2.1)) p ∂intensity a) = _
  rw [setIntegral_indicator B.measurable,setIntegral_indicator B.measurable,he,hzero,
    integral_zero_measure,zero_sub]
  exact congrArg Neg.neg (tail_integral hu hb hm a t _ hi).2

include hu hb hm in
theorem no_mark_of_lt {ω : Ω} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) < firstMark D hu hb hm ω) :
    ω ∈ absent D (upperBand a t hu hb hm) := by
  by_contra hn
  exact ht.not_ge (sInf_le ⟨t,rfl,hn⟩)

variable [F.IsComplete P]

include hu hb hm in
theorem corrected_path (h : testPred F H) (hf : testSquare P T U H)
    (hi : Compensated D (markPart T U (Ioc 0 M) H) I)
    (hj : Unified.Stable.IsIntegral D (fun ω p => markPart T U (Ioi 0) H (ω,p)) J) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ω ∈ absent D (upperBand a t hu hb hm) →
      J t ω = I t ω - tailDrift a t U M H ω := by
  filter_upwards [hj.unique (add_back D hu hb hm h hf hi),tail_path D hu hb hm hf] with ω he hv
  intro t ht hn
  simpa only [Pi.add_apply,hv t ht hn,sub_eq_add_neg] using he t

include hu hb hm in
theorem both_caps_path (h : testPred F H) (hf : testSquare P T U H) (hr : M ≤ R)
    (hi : Compensated D (markPart T U (Ioc 0 M) H) I)
    (hj : Compensated D (markPart T U (Ioc 0 R) H) J) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) < firstMark D hu hb hm ω →
      I t ω - tailDrift a t U M H ω = J t ω - tailDrift a t U R H ω := by
  have hR := hm.trans_le hr
  have hx := add_back D hu hb hm h hf hi
  filter_upwards [corrected_path D hu hb hm h hf hi hx,
    corrected_path D hu hb hR h hf hj hx] with ω hx' hy'
  intro t ht ht'
  have hn := no_mark_of_lt D hu hb hm ht'
  have hn' : ω ∈ absent D (upperBand a t hu hb hR) :=
    measure_mono_null (show (upperBand a t hu hb hR).carrier ⊆ (upperBand a t hu hb hm).carrier
      from fun p hp => ⟨hp.1,hp.2.1,hr.trans_lt hp.2.2⟩) hn
  exact (hx' t ht hn).symm.trans (hy' t ht hn')

variable [F.IsRightContinuous]

include hu hb hm in
/-- One adapted càdlàg modification of the conditional localized integral
works simultaneously at all times on the no-large-mark event. -/
theorem retained_path (h : testPred F H) (hf : testSquare P T U H) :
    let B := upperBand a T hu hb hm
    let L := (small_local hu hm h hf a).some
    ∃ K : ℝ≥0 → Ω → ℝ, Adapted F K ∧ (∀ ω, IsCadlag (fun t => K t ω)) ∧
      (∀ t, K t =ᵐ[capMeasure D B] capLocal D B (part_pred hu measurableSet_Ioc h)
        (part_retained hu hb hm a T H) (capStops D B L) t) ∧
      (∀ J, Unified.Stable.IsIntegral D (fun ω p => markPart T U (Ioi 0) H (ω,p)) J →
        ∀ᵐ ω ∂capMeasure D B, ∀ t ≤ T, J t ω = K t ω - tailDrift a t U M H ω) ∧
      (∀ J, Unified.Stable.IsIntegral D (fun ω p => markPart T U (Ioi 0) H (ω,p)) J →
        ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) < firstMark D hu hb hm ω →
          J t ω = K t ω - tailDrift a t U M H ω) := by
  intro B L
  have hk : MarkedPredictable F (markPart T U (Ioc 0 M) H) := part_pred hu measurableSet_Ioc h
  have hi := D.integral_spec L.cost_finite hk
  have hc := hi.compensated hk L.cost_finite
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D B)
  refine ⟨D.integral L.cost_finite hk,D.integral_adapted _ _,D.integral_cadlag _ _,?_,?_,?_⟩
  · intro t
    exact (hac.ae_eq (hi.localized_eq hk L t)).trans
      (localized_switch D B hk (part_retained hu hb hm a T H) L t)
  · intro J hj
    have hw : ∀ᵐ ω ∂capMeasure D B, ω ∈ absent D B := ae_cond_mem (μ := P) (absent_meas D B)
    filter_upwards [hw,hac.ae_le (corrected_path D hu hb hm h hf hc hj)] with ω hn he
    intro t ht
    exact he t ht (measure_mono_null (show (upperBand a t hu hb hm).carrier ⊆ B.carrier
      from fun p hp => ⟨⟨hp.1.1,hp.1.2.trans ht⟩,hp.2⟩) hn)
  intro J hj
  filter_upwards [corrected_path D hu hb hm h hf hc hj] with ω he
  exact fun t ht ht' => he t ht (no_mark_of_lt D hu hb hm ht')

end Unified.Theory10
#print axioms Unified.Theory10.retained_path
#print axioms Unified.Theory10.both_caps_path
