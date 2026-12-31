import JointTransport.Canonical
import Unified.Local16.StrongEqualWalsh
import Unified.Local16.StrongEqualMarks
import Unified.Theory09.StoppedCoord
import Unified.BridgeLimitPath
import G23FixedLaws

/- Reflection under a law map only for measurable predicates. In particular
we do not assume a pointwise inverse, or reflection of arbitrary null sets. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.JointTransport
open Local16.Strong Gaussian
open SHEUnified.Group22.PathReader (leftDensity predictable time)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

section Continuity
open Local16.Strong.Stamp

theorem continuous_meas : MeasurableSet {x : Cad | Continuous x.val} := by
  let := Stamp.state_polish
  let := TopologicalSpace.upgradeIsCompletelyMetrizable State
  let test (x : Cad) := ∀ n k : ℕ, ∃ l : ℕ, ∀ i j : ℕ,
    q i < (n:ℝ≥0) ∧ q j < (n:ℝ≥0) ∧ dist (q i) (q j) < eps l →
    dist (x.val (q i)) (x.val (q j)) ≤ eps k
  have h : {x : Cad | Continuous x.val} = {x | test x} := by
    ext x
    change Continuous x.val ↔ test x
    constructor
    · intro hx n k
      have hc := (isCompact_Icc (a:=(0:ℝ≥0)) (b:=(n:ℝ≥0))).uniformContinuousOn_of_continuous
        hx.continuousOn
      obtain ⟨r,hr,hh⟩ := Metric.uniformContinuousOn_iff.mp hc (eps k) (eps_pos k)
      obtain ⟨l,hl⟩ := small hr
      exact ⟨l,fun i j a => (hh _ ⟨zero_le,a.1.le⟩ _ ⟨zero_le,a.2.1.le⟩
        (a.2.2.trans hl)).le⟩
    intro hx
    apply continuous_iff_continuousAt.mpr
    intro t
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt t
    obtain ⟨k,hk⟩ := small he
    obtain ⟨l,hl⟩ := hx n k
    have ht (s : ℝ≥0) : Tendsto (x.val ∘ q) (right s) (𝓝 (x.val s)) :=
      (x.property.isRightContinuous s).tendsto.comp tendsto_comap
    filter_upwards [gt_mem_nhds hn,Metric.ball_mem_nhds t (eps_pos l)] with s hs hst
    refine lt_of_le_of_lt ?_ hk
    have hst' : dist s t < eps l := hst
    apply le_of_tendsto ((tendsto_const_nhds (x:=x.val s)).dist (ht t))
    filter_upwards [(right_lim t).eventually (gt_mem_nhds hn),
      ((tendsto_const_nhds (x:=s)).dist (right_lim t)).eventually (gt_mem_nhds hst')]
      with j hj hsj
    apply le_of_tendsto ((ht s).dist (tendsto_const_nhds (x:=x.val (q j))))
    filter_upwards [(right_lim s).eventually (gt_mem_nhds hs),
      ((right_lim s).dist (tendsto_const_nhds (x:=q j))).eventually (gt_mem_nhds hsj)]
      with i hi hij using hl i j ⟨hi,hj,hij⟩
  rw [h]
  simp only [test,ofPred_forall,ofPred_exists]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (((measurable_pi_apply (q i)).comp measurable_subtypeVal).dist
        ((measurable_pi_apply (q j)).comp measurable_subtypeVal)) measurable_const

end Continuity

variable {Ω B : Type*} [m : MeasurableSpace Ω] [c : MeasurableSpace B]
    {P : Measure Ω} {R : Measure B} {F : Filtration ℝ≥0 m} {H : Filtration ℝ≥0 c}
    {p : Ω → B} {x : B → Cad} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {α : ℝ} {μ : FiniteMeasure ℝ}

theorem descend_data (hp : MeasurePreserving p P R) (hx : Measurable x)
    (ha : Adapted H (track x)) (hd : Paths.WeakData P F α μ X u)
    (he : ∀ᵐ w ∂P, ∀ t, (x (p w)).val t = X t w) :
    Paths.WeakData R H α μ (track x) (leftDensity (track x)) := by
  refine ⟨ha,?_,ae_of_all _ fun z => (x z).property,?_,predictable ha,valid_product hx ?_⟩
  · refine reflect_ae hp (((ha 0).mono (H.le 0) le_rfl) (measurableSet_singleton μ)) ?_
    filter_upwards [he,hd.initial] with w hw h using (hw 0).trans h
  · intro hα
    refine reflect_ae hp (continuous_meas.preimage hx) ?_
    filter_upwards [he,hd.gaussian hα] with w hw h
    change Continuous (x (p w)).val
    rw [funext hw]
    exact h
  · refine reflect_ae hp (valid_meas.preimage hx) ?_
    filter_upwards [he,Measure.ae_ae_of_ae_prod hd.leftDensity] with w hw hu
    refine (scan_agrees (ω:=w) (x:=x (p w)) hd.predictable ?_).1
    rw [funext hw]
    exact hu

theorem bounded_time {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (b : ℝ≥0) :
    IntegrableOn (fun s : ℝ => f s.toNNReal) (Icc 0 (b:ℝ)) volume := by
  obtain ⟨M,hM⟩ := (isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc (a:=0) (b:=b))).exists_norm_le
  refine Measure.integrableOn_of_bounded (M:=M) (by finiteness)
    (hf.isRightContinuous.measurable.comp measurable_real_toNNReal).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hM _ ⟨s.toNNReal,⟨bot_le,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩,rfl⟩

theorem primitive_right {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    IsRightContinuous (fun t : ℝ≥0 => ∫ s in Ioc (0:ℝ) t, f s.toNNReal) := by
  intro t
  let b := t + 1
  have htb : t < b := by unfold b; exact lt_add_one _
  refine (intervalIntegral.continuousOn_primitive (bounded_time hf b) _
    ⟨t.2,htb.le⟩).tendsto.comp ?_
  refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.continuous_coe.continuousWithinAt,?_⟩
  filter_upwards [Ioo_mem_nhdsGT htb] with s hs using ⟨s.2,hs.2.le⟩

theorem drift_meas (hx : Measurable x) {f : ℝ → ℝ} (hf : IsTest f) (t : ℝ≥0) :
    Measurable (fun z => ∫ s in Ioc (0:ℝ) t, drift (track x) f z s) := by
  let K (r : ℝ≥0) (z : B) := pair ((x z).val r) (deriv (deriv f))
  have h := Theory09.second_test hf
  have hm (r) : Measurable (K r) := (Theory09.pair_meas h).comp
    ((measurable_pi_apply r).comp (measurable_subtypeVal.comp hx))
  have hr (z) : IsRightContinuous (fun r => K r z) :=
    (x z).property.isRightContinuous.continuous_comp (Theory09.pair_cont h)
  have mK := BridgeLimit.joint_of_right (I:=K) hm hr
  have mp : Measurable (fun z : B × ℝ => (z.2.toNNReal,z.1)) :=
    measurable_snd.real_toNNReal.prodMk measurable_fst
  exact ((mK.comp mp).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Ioc (0:ℝ) t))).measurable

theorem descend_dynamics (hp : MeasurePreserving p P R) (hx : Measurable x)
    {f : ℝ → ℝ} (hf : IsTest f) {I : ℝ≥0 → Ω → ℝ} {J : ℝ≥0 → B → ℝ}
    (hj : ∀ t, Measurable (J t)) (hr : ∀ z, IsRightContinuous (fun t => J t z))
    (he : ∀ᵐ w ∂P, ∀ t, (x (p w)).val t = X t w)
    (hi : ∀ᵐ w ∂P, ∀ t, I t w = J t (p w))
    (hd : Shift.Dynamics P (fun _ => μ) X f I) :
    Shift.Dynamics R (fun _ => μ) (track x) f J := by
  let L (t : ℝ≥0) (z : B) := pair ((x z).val t) f
  let K (t : ℝ≥0) (z : B) := pair μ f +
    (1/2:ℝ) * (∫ s in Ioc (0:ℝ) t, drift (track x) f z s) + J t z
  have heq (t) : L t =ᵐ[R] K t := by
    have ml : Measurable (L t) := (Theory09.pair_meas hf).comp
      ((measurable_pi_apply t).comp (measurable_subtypeVal.comp hx))
    have mk : Measurable (K t) :=
      (measurable_const.add (measurable_const.mul (drift_meas hx hf t))).add (hj t)
    refine reflect_ae hp (A:=fun z => L t z = K t z) (measurableSet_eq_fun ml mk) ?_
    filter_upwards [he,hi,hd] with w hw hw' hw''
    have hD : drift (track x) f (p w) = drift X f w := by
      funext s
      simp only [drift,track,hw]
    simp only [L,K,hD,hw,← hw']
    exact (hw''.2 t).2.2.2
  have h₂ := Theory09.second_test hf
  filter_upwards [ae_all_iff.mpr fun i => heq (denseSeq ℝ≥0 i)] with z hz
  refine ⟨hf.1.continuous.integrable_of_hasCompactSupport hf.2,fun t =>
    ⟨hf.1.continuous.integrable_of_hasCompactSupport hf.2,
      h₂.1.continuous.integrable_of_hasCompactSupport h₂.2,?_,?_⟩⟩
  · exact (bounded_time ((x z).property.continuous_comp (Theory09.pair_cont h₂)) t).mono_set
      Ioc_subset_Icc_self
  · have hl : IsRightContinuous (fun s => L s z) :=
      (x z).property.isRightContinuous.continuous_comp (Theory09.pair_cont hf)
    have hk : IsRightContinuous (fun s => K s z) :=
      (IsRightContinuous.const.add (IsRightContinuous.const.mul
        (primitive_right ((x z).property.continuous_comp (Theory09.pair_cont h₂))))).add (hr z)
    apply tendsto_nhds_unique_of_frequently_eq (hl t) (hk t)
    apply frequently_iff.mpr
    intro U hU
    obtain ⟨r,hr',hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
    obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (show t < r from hr'))
    exact ⟨_,hsub hn,hz n⟩

end Unified.JointTransport

#check @Unified.JointTransport.continuous_meas
#print axioms Unified.JointTransport.continuous_meas
#check @Unified.JointTransport.descend_data
#print axioms Unified.JointTransport.descend_data
#check @Unified.JointTransport.bounded_time
#print axioms Unified.JointTransport.bounded_time
#check @Unified.JointTransport.primitive_right
#print axioms Unified.JointTransport.primitive_right
#check @Unified.JointTransport.drift_meas
#print axioms Unified.JointTransport.drift_meas
#check @Unified.JointTransport.descend_dynamics
#print axioms Unified.JointTransport.descend_dynamics
