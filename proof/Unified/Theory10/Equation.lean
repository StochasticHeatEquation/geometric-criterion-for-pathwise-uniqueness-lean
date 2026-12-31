import Unified.Theory10.Marks
import Unified.Theory10.Local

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

def tailDrift (a : Index) (T : ℝ≥0) (U : Set ℝ) (M : ℝ) (H : Ω → ℝ≥0 × ℝ → ℝ)
    (ω : Ω) : ℝ :=
  (∫ z in Ioi M, z ∂marks a) * ∫ p in Ioc 0 T ×ˢ U, H ω p ∂timeSpace

omit m in
theorem mark_split (T : ℝ≥0) (U : Set ℝ) (H : Ω → ℝ≥0 × ℝ → ℝ) (hm : 0 < M) :
    markPart T U (Ioi 0) H = markPart T U (Ioc 0 M) H + markPart T U (Ioi M) H := by
  funext z
  rw [Pi.add_apply]
  unfold markPart
  by_cases hz : z.2 ∈ Ioc 0 T ×ˢ U ×ˢ Ioi (0 : ℝ)
  · rw [indicator_of_mem hz]
    by_cases h : z.2.2.2 ≤ M
    · have hs : z.2 ∈ Ioc 0 T ×ˢ U ×ˢ Ioc 0 M := ⟨hz.1,hz.2.1,hz.2.2,h⟩
      have hl : z.2 ∉ Ioc 0 T ×ˢ U ×ˢ Ioi M := fun e => not_lt.mpr h e.2.2
      rw [indicator_of_mem hs,indicator_of_notMem hl,add_zero]
    have hs : z.2 ∉ Ioc 0 T ×ˢ U ×ˢ Ioc 0 M := fun e => h e.2.2.2
    have hl : z.2 ∈ Ioc 0 T ×ˢ U ×ˢ Ioi M := ⟨hz.1,hz.2.1,lt_of_not_ge h⟩
    rw [indicator_of_notMem hs,indicator_of_mem hl,zero_add]
  have hs : z.2 ∉ Ioc 0 T ×ˢ U ×ˢ Ioc 0 M := fun e => hz ⟨e.1,e.2.1,e.2.2.1⟩
  have hl : z.2 ∉ Ioc 0 T ×ˢ U ×ˢ Ioi M := fun e => hz ⟨e.1,e.2.1,hm.trans e.2.2⟩
  rw [indicator_of_notMem hz,indicator_of_notMem hs,indicator_of_notMem hl,add_zero]

omit m in
include hu hb hm in
theorem part_retained (a : Index) (T : ℝ≥0) (H : Ω → ℝ≥0 × ℝ → ℝ) :
    RetainedOn (upperBand a T hu hb hm) (markPart T U (Ioc 0 M) H) := by
  intro z hz
  exact indicator_of_notMem (show z.2 ∉ Ioc 0 T ×ˢ U ×ˢ Ioc 0 M from
    fun h => (not_le.mpr hz.2.2) h.2.2.2) _

include hu hb hm in
theorem tail_value (hf : testSquare P T U H) :
    ∀ᵐ ω ∂P, ω ∈ absent D (upperBand a T hu hb hm) →
      D.value (markPart T U (Ioi M) H) T ω = -tailDrift a T U M H ω := by
  let B := upperBand a T hu hb hm
  have he : {p : Point | p.1 ≤ T} ∩ B.carrier = B.carrier :=
    inter_eq_self_of_subset_right fun _ h => h.1.2
  filter_upwards [hf] with ω hw
  intro hn
  have hzero : (D.N ω).restrict B.carrier = 0 := Measure.restrict_eq_zero.mpr hn
  change (∫ p in {p : Point | p.1 ≤ T},
    B.carrier.indicator (fun q : Point => q.2.2 * H ω (q.1,q.2.1)) p ∂D.N ω) -
    (∫ p in {p : Point | p.1 ≤ T},
    B.carrier.indicator (fun q : Point => q.2.2 * H ω (q.1,q.2.1)) p ∂intensity a) = _
  rw [setIntegral_indicator B.measurable,setIntegral_indicator B.measurable,he,hzero,
    integral_zero_measure,zero_sub]
  exact congrArg Neg.neg (tail_integral hu hb hm a T _ hw).2

variable [F.IsComplete P]
include hu hb hm in
theorem add_back (h : testPred F H) (hf : testSquare P T U H)
    (hi : Compensated D (markPart T U (Ioc 0 M) H) I) :
    IsIntegral D (fun ω p => markPart T U (Ioi 0) H (ω,p))
      (I + D.value (markPart T U (Ioi M) H)) := by
  have hv := large_local hu hb hm hf a
  have hk : MarkedPredictable F (markPart T U (Ioi M) H) := part_pred hu measurableSet_Ioi h
  have hj := (D.canonical_iff _ _).mp (D.converges_one hk hv)
  rw [mark_split T U H hm]
  exact Unified.Stable.IsIntegral.add (g := markPart T U (Ioc 0 M) H) (f := markPart T U (Ioi M) H)
    hi.isIntegral hj hi.localCost hv.localCost hi.predictable hk

include hu hb hm in
theorem same_test (h : testPred F H) (hf : testSquare P T U H) (hr : M ≤ R)
    (hi : Compensated D (markPart T U (Ioc 0 M) H) I)
    (hj : Compensated D (markPart T U (Ioc 0 R) H) J) :
    ∀ᵐ ω ∂P, ω ∈ absent D (upperBand a T hu hb hm) →
      I T ω - tailDrift a T U M H ω = J T ω - tailDrift a T U R H ω := by
  have hR := hm.trans_le hr
  have e := (add_back D hu hb hm h hf hi).unique (add_back D hu hb hR h hf hj)
  filter_upwards [e,tail_value D hu hb hm hf,tail_value D hu hb hR hf] with ω he hu' hv
  intro hn
  have hn' : ω ∈ absent D (upperBand a T hu hb hR) :=
    measure_mono_null (show (upperBand a T hu hb hR).carrier ⊆ (upperBand a T hu hb hm).carrier
      from fun p hp => ⟨hp.1,hp.2.1,hr.trans_lt hp.2.2⟩) hn
  simpa only [Pi.add_apply,hu' hn,hv hn',sub_eq_add_neg] using he T

variable [F.IsRightContinuous]

/-- A conditional evaluation at a deterministic terminal test, built from
the retained isometry and stopping times of the pathwise square clock. -/
def capEval (h : testPred F H) (hf : testSquare P T U H) : Ω → ℝ :=
  capLocal D (upperBand a T hu hb hm) (part_pred hu measurableSet_Ioc h)
    (part_retained hu hb hm a T H) (capStops D _ (small_local hu hm h hf a).some) T

include hu hb hm in
theorem cap_evaluation (h : testPred F H) (hf : testSquare P T U H) (hr : M ≤ R)
    (hj : Compensated D (markPart T U (Ioc 0 R) H) J) :
    ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm),
      J T ω - tailDrift a T U R H ω =
        capEval D hu hb hm h hf ω - tailDrift a T U M H ω := by
  let L := (small_local hu hm h hf a).some
  have hk : MarkedPredictable F (markPart T U (Ioc 0 M) H) := part_pred hu measurableSet_Ioc h
  have hi := D.integral_spec L.cost_finite hk
  have hc := hi.compensated hk L.cost_finite
  let B := upperBand a T hu hb hm
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D B)
  have hw : ∀ᵐ ω ∂capMeasure D B, ω ∈ absent D B := ae_cond_mem (μ := P) (absent_meas D B)
  filter_upwards [hw,hac.ae_le (same_test D hu hb hm h hf hr hc hj),
    hac.ae_le (hi.localized_eq hk L T),
    localized_switch D B hk (part_retained hu hb hm a T H) L T] with ω hn he hx hy
  exact (he hn).symm.trans (congrArg (fun x => x - tailDrift a T U M H ω) (hx.trans hy))

include hu hb hm in
/-- For each fixed terminal time and observation, transfer a larger-cap mild
identity with its own integrand to the smaller-cap equation. -/
theorem mild_switch (h : testPred F H) (hf : testSquare P T U H) (hr : M ≤ R)
    (hj : Compensated D (markPart T U (Ioc 0 R) H) J) {X A : Ω → ℝ}
    (he : ∀ᵐ ω ∂P, X ω = A ω + J T ω - tailDrift a T U R H ω) :
    ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm),
      X ω = A ω + capEval D hu hb hm h hf ω - tailDrift a T U M H ω := by
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D (upperBand a T hu hb hm))
  filter_upwards [hac.ae_le he,cap_evaluation D hu hb hm h hf hr hj] with ω hx hy
  rw [hx,add_sub_assoc,hy,add_sub_assoc]

include hu hb hm in
theorem mild_before_first (h : testPred F H) (hf : testSquare P T U H) (hr : M ≤ R)
    (hj : Compensated D (markPart T U (Ioc 0 R) H) J) {X A : Ω → ℝ}
    (he : ∀ᵐ ω ∂P, X ω = A ω + J T ω - tailDrift a T U R H ω) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < firstMark D hu hb hm ω →
      X ω = A ω + capEval D hu hb hm h hf ω - tailDrift a T U M H ω := by
  let B := upperBand a T hu hb hm
  have hac : P.restrict (absent D B) ≪ capMeasure D B :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
  have hs := (ae_restrict_iff' (absent_meas D B)).mp
    (hac.ae_le (mild_switch D hu hb hm h hf hr hj he))
  filter_upwards [before_first D hu hb hm T,hs] with ω hω hw using fun ht => hw (hω.mp ht)

end Unified.Theory10
#print axioms Unified.Theory10.mild_before_first
