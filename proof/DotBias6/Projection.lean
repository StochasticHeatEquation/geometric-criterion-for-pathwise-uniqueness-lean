import DotBias6.Sampling
import Unified.Local16.Full
import Unified.Local16.BiasLift

/-! Density projection at arrival times and under the diffuse time marginal.
Derived from Local16.{Projection,Optional,Factor} and the observable_jumps
argument of Local17.PinSHEClosedConditionalPathRecovery at 710c9d1. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

private lemma observable_jumps {E : Type*} [TopologicalSpace E] {X : ℝ≥0 → E}
    (hX : IsCadlag X) {F : E → ℝ} (hF : Continuous F) :
    {t | F (X.leftLim t) ≠ F (X t)}.Countable := by
  let D (U : Set ℝ) := {r | F (X r) ∈ U}
  let J (U : Set ℝ) := {t | t ∈ D U ∧ 𝓝[D U ∩ Iio t] t = ⊥}
  have hJ : (⋃ U ∈ countableBasis ℝ, J U).Countable :=
    (countable_countableBasis ℝ).biUnion fun _ _ => countable_setOfPred_isolated_left_within
  refine hJ.mono ?_
  intro t ht
  obtain ⟨U, V, hU, hV, hu, hv, hd⟩ := t2_separation
    (show F (X.leftLim t) ≠ F (X t) from ht)
  obtain ⟨W, hw, hw', hwv⟩ := (isBasis_countableBasis ℝ).mem_nhds_iff.mp (hV.mem_nhds hv)
  refine mem_iUnion₂.mpr ⟨W, hw, hw', empty_mem_iff_bot.mp ?_⟩
  have he : ∀ᶠ r in 𝓝[<] t, F (X r) ∈ U :=
    ((hF.tendsto _).comp (hX.tendsto_nhdsLT_leftLim t)).eventually (hU.mem_nhds hu)
  have h' := he.filter_mono (nhdsWithin_mono t (inter_subset_right (s := D W)))
  exact mem_of_superset (inter_mem self_mem_nhdsWithin h') fun r hr =>
    disjoint_left.mp hd hr.2 (hwv hr.1.1)

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {k : Ω × Point → ℝ}

theorem left_ae (a : Index) (ha : Adapted F Z)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) :
    ∀ᵐ p ∂intensity a, ∀ᵐ ω ∂P, leftWeight Z (ω,p) = Z p.1 ω := by
  classical
  obtain ⟨B,hs,hb,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  let U := fun t (ω : Ω) => if ω ∈ B then (0 : ℝ) else Z t ω
  have hm (t) : Measurable (U t) :=
    Measurable.ite hb measurable_const ((ha t).mono (F.le t) le_rfl)
  have hr (ω) : IsRightContinuous (fun t => U t ω) := by
    by_cases h : ω ∈ B
    · simp only [U,ite_eq_left h]
      exact fun _ => tendsto_const_nhds
    · simp only [U,ite_eq_right h]
      exact (show IsCadlag (fun t => Z t ω) from Classical.byContradiction fun h' => h (hs h')).isRightContinuous
  have hu : Measurable (fun z : Ω × Point => U z.2.1 z.1) :=
    (Unified.BridgeLimit.joint_of_right hm hr).comp (measurable_snd.fst.prodMk measurable_fst)
  have he : ∀ᵐ p ∂intensity a, ∀ᵐ ω ∂P, leftWeight Z (ω,p) = U p.1 ω := by
    apply (Measure.ae_ae_comm (p := fun ω p => leftWeight Z (ω,p) = U p.1 ω)
      (measurableSet_eq_fun (leftWeight_pred ha).measurable hu)).mp
    filter_upwards [hc,hn,measure_eq_zero_iff_ae_notMem.mp h0] with ω h hnn hw
    have hj : {t | Function.leftLim (fun r => Z r ω) t ≠ Z t ω}.Countable :=
      observable_jumps h continuous_id
    have hav := (ae_ball_iff hj).mpr fun t _ => no_fixed_time a t
    filter_upwards [hav,no_fixed_time a 0] with p hp hp0
    have hfix : Function.leftLim (fun r => Z r ω) p.1 = Z p.1 ω :=
      Classical.byContradiction fun hne => hp p.1 hne rfl
    rw [leftWeight, upperLeft_eq h (pos_of_ne_zero hp0),hfix, ENNReal.toReal_ofReal (hnn p.1)]
    simp [U,hw]
  filter_upwards [he] with p h
  filter_upwards [h,measure_eq_zero_iff_ae_notMem.mp h0] with ω hω hw
  simpa [U,hw] using hω

theorem project_left (a : Index) (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω))
    (hk : MarkedPredictable F k) (T : ℝ≥0) :
    (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (k (ω,p)) ∂intensity a ∂law P Z T) =
      ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (leftWeight Z (ω,p)) *
        ENNReal.ofReal (k (ω,p)) ∂intensity a ∂P := by
  let : IsProbabilityMeasure (law P Z T) := probability hm hn h0 T
  have ha : Adapted F Z := fun t => (hm.1 t).measurable
  have hl := (leftWeight_pred ha).measurable.ennreal_ofReal
  conv_lhs => rw [lintegral_lintegral_swap hk.measurable.ennreal_ofReal.aemeasurable]
  conv_rhs => rw [lintegral_lintegral_swap (hl.mul hk.measurable.ennreal_ofReal).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (before_meas T),
    ae_restrict_of_ae (left_ae a ha hn hc)] with p hp hleft
  rw [project hm hn (show p.1 ≤ T from hp) (section_meas hk p).ennreal_ofReal]
  apply lintegral_congr_ae
  filter_upwards [hleft] with ω h
  rw [h]

variable [F.IsComplete P]

theorem select_atoms (D : MarkedPRM a P F) (w : Test a F) (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) :
    (∫⁻ ω, D.N ω (w.chosen ω ∩ before T) ∂Bias.law P Z T) =
      ∫⁻ ω, ∫⁻ p in w.chosen ω ∩ before T, ENNReal.ofReal (Z p.1 ω) ∂D.N ω ∂P := by
  have hs (n : ℕ) := sample_event hm hn hc (w.nth_le D T n) (w.nth_event D T n)
  have hac : Bias.law P Z T ≪ P := withDensity_absolutelyContinuous _ _
  have he : (fun ω => D.N ω (w.chosen ω ∩ before T)) =ᵐ[Bias.law P Z T]
      (fun ω => ∑' n, (w.occurs D T n).indicator (fun _ => (1 : ℝ≥0∞)) ω) := by
    filter_upwards [(w.sum_selected D T).filter_mono hac.ae_le] with ω hw
    simpa using hw (fun _ => 1) measurable_const
  have hf : (fun ω => ∫⁻ p in w.chosen ω ∩ before T, ENNReal.ofReal (Z p.1 ω) ∂D.N ω)
      =ᵐ[P] (fun ω => ∑' n, (w.occurs D T n).indicator
        (fun x => ENNReal.ofReal (Z (w.nth D T n x) x)) ω) := by
    filter_upwards [w.sum_selected D T,hc] with ω hw hp
    have h := Unified.BridgeLimit.joint_of_right (I := fun t (_ : Unit) => Z t ω)
      (fun _ => measurable_const) (fun _ => hp.isRightContinuous)
    exact hw _ (h.comp (measurable_prodMk_right (y := ()))).ennreal_ofReal
  rw [lintegral_congr_ae he,lintegral_congr_ae hf,lintegral_tsum
    (fun n => (measurable_const.indicator (w.occurs_meas D T n)).aemeasurable),
    lintegral_tsum (fun n => (hs n).1)]
  refine tsum_congr fun n => ?_
  rw [lintegral_indicator (w.occurs_meas D T n),lintegral_indicator (w.occurs_meas D T n),
    setLIntegral_const,one_mul]
  exact (hs n).2

theorem field_atoms (D : MarkedPRM a P F) (w : Test a F) (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) :
    (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (w.k (ω,p)) ∂D.N ω ∂law P Z T) =
      ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (Z p.1 ω) *
        ENNReal.ofReal (w.k (ω,p)) ∂D.N ω ∂P := by
  refine Eq.trans ?_ ((select_atoms (T := T) D w hm hn hc).trans ?_)
  · refine lintegral_congr fun ω => ?_
    simpa using (w.weighted ω (D.N ω) T (fun _ => 1)).symm
  · exact lintegral_congr fun ω => w.weighted ω _ T (fun p => ENNReal.ofReal (Z p.1 ω))

#print axioms left_ae
#print axioms project_left
#print axioms field_atoms
end DotBias6
