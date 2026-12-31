import Unified.Local16.BiasPrefixActualShift

open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem Real
open Unified.Local16 Unified.Couple Unified.Stable
open scoped NNReal ENNReal Topology symmDiff
noncomputable section
namespace Unified.Local16
namespace BiasPrefixScope
open Unified.DotTakeover
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {X Y : Paths.Process Ω} {J : ℕ} {k a δ C : ℝ}

/-- The original strict mass exceedance, with the right endpoint included,
is measurable in the original completed filtration. -/
theorem mass_exceeds_meas
    (ad : ∀ t, Measurable[F t] (fun w => massDifference X Y w t))
    (cad : ∀ᵐ w ∂P, IsCadlag (massDifference X Y w))
    {r T : ℝ≥0} (hr : r ≤ T) :
    MeasurableSet[F T] (massExceeds X Y r T C) := by
  obtain ⟨E,em,ee⟩ := massExceeds_countable (K:=C) (P:=P) ad cad hr
  let V := massExceeds X Y r T C
  have hEV : E =ᵐ[P] V := by
    filter_upwards [ee] with w hw
    exact hw.symm
  have hn : MeasurableSet[F T] (E ∆ V) :=
    Filtration.IsComplete.measurableSet_of_null (measure_symmDiff_eq_zero_iff.mpr hEV) T
  change MeasurableSet[F T] V
  rw [← symmDiff_symmDiff_cancel_left E V]
  exact em.symmDiff hn

/-- The deterministic finite maximum representing the original U is
measurable, with no restriction on the sign of M outside the physical
full-measure event. -/
theorem penalty_meas (M : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (M t)) :
    Measurable (prefixPenalty M J a δ) := by
  classical
  let f (i : ℕ) (w : Ω) : ℝ≥0 :=
    Real.toNNReal (-log (M (prefixTime J i) w / (prefixScale i : ℝ)^a) - δ*i)
  have hf (i : ℕ) : Measurable (f i) :=
    measurable_real_toNNReal.comp ((((hm _).div_const _).log.neg).sub_const _)
  have hI (I : Finset ℕ) : Measurable (fun w => I.sup (fun i => f i w)) := by
    induction I using Finset.induction_on with
    | empty => simpa using (measurable_const : Measurable (fun _ : Ω => (0:ℝ≥0)))
    | @insert i I hi ih =>
      simp only [Finset.sup_insert]
      change Measurable (fun w => max (f i w) (I.sup (fun j => f j w)))
      exact (hf i).max ih
  unfold prefixPenalty
  exact NNReal.continuous_coe.measurable.comp (hI (Finset.range (J+1)))

/-- Exact original event measurability: cadlag is used for the continuous-
time mass supremum; the profile/log sums and penalty are finite dyadic
observations. All use the P-completed filtration, not completeness of Q. -/
theorem good_meas
    (hx : Adapted F X) (hy : Adapted F Y)
    (cx : ∀ᵐ w ∂P, IsCadlag (fun t => X t w))
    (cy : ∀ᵐ w ∂P, IsCadlag (fun t => Y t w))
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)) :
    MeasurableSet (biasPrefixGood X Y J k a δ C) := by
  have ad := massDifference_adapted hx hy
  have cad := massDifference_cadlag cx cy
  have hm0 : MeasurableSet (massExceeds X Y 0 (prefixTime J 0) C) :=
    F.le _ _ (mass_exceeds_meas ad cad zero_le)
  have hU : Measurable (prefixPenalty (fun t w => massDifference X Y w t) J a δ) :=
    penalty_meas _ (fun t => (ad t).mono (F.le t) le_rfl)
  have hp (i : ℕ) : Measurable (profileMoment X Y J i) :=
    (((normalized_meas_actual hx hy ho _ (f:=squareTest)
      (by unfold squareTest; fun_prop)).ennreal_toReal).div_const _).mono (F.le _) le_rfl
  have hb (i : ℕ) : Measurable (biasLowHeight Y J k i (prefixTime J i)) := by
    have h : (prefixTime J i:ℝ) < 32*Segment.scale i + Segment.v J i := by
      rw [BiasSegmentGlue.time_eq]
      linarith [Segment.scale_pos i]
    have he : biasLowHeight Y J k i (prefixTime J i) = Segment.B Y k J i (Segment.v J i) := by
      funext w
      rw [BiasSegmentGlue.height_eq h w,BiasSegmentGlue.time_eq]
    rw [he]
    exact (Segment.B_meas (m:=m) (k:=k) hy (b:=Segment.v J i) le_rfl le_rfl).mono (F.le _) le_rfl
  let g (i : ℕ) (w : Ω) := profileMoment X Y J i w +
      log (1+biasLowHeight Y J k i (prefixTime J i) w)
  have hg (i : ℕ) : Measurable (g i) := (hp i).add ((measurable_const.add (hb i)).log)
  have hs (I : Finset ℕ) : Measurable (fun w => ∑ i ∈ I, g i w) := by
    classical
    induction I using Finset.induction_on with
    | empty => simpa using (measurable_const : Measurable (fun _ : Ω => (0:ℝ)))
    | @insert i I hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hg i).add ih
  let T := {n : ℕ // 1 ≤ n ∧ n ≤ J}
  let E (n : T) := {w | (∑ i ∈ Finset.Ioc 0 n.val, g i w) ≤
      C*(n.val+1+prefixPenalty (fun t w => massDifference X Y w t) J a δ w)}
  have hE (n : T) : MeasurableSet (E n) :=
    measurableSet_le (hs _) ((measurable_const.add hU).const_mul _)
  have eq : biasPrefixGood X Y J k a δ C =
      (massExceeds X Y 0 (prefixTime J 0) C)ᶜ ∩ ⋂ n : T, E n := by
    ext w
    simp only [biasPrefixGood,mem_setOf_eq,mem_inter_iff,mem_compl_iff,mem_iInter]
    constructor
    · rintro ⟨hm,h⟩
      refine ⟨hm,fun n => ?_⟩
      exact h n.val n.property.1 n.property.2
    · rintro ⟨hm,h⟩
      exact ⟨hm,fun n hn hj => h ⟨n,hn,hj⟩⟩
  rw [eq]
  exact hm0.compl.inter (MeasurableSet.iInter hE)

end BiasPrefixScope
end Unified.Local16

#print axioms Unified.Local16.BiasPrefixScope.mass_exceeds_meas
#print axioms Unified.Local16.BiasPrefixScope.penalty_meas
#print axioms Unified.Local16.BiasPrefixScope.good_meas
