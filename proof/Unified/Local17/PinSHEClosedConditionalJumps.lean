/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/Jumps.lean. -/
module

public import Unified.Local17.PinSHEClosedConditionalPathRecovery
public import Unified.Local17.PinSHEClosedConditionalSeparating
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Joint measurability of jumps by real-valued observations. -/
@[expose] public section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology NNReal BoundedContinuousFunction
namespace G17Closed.Conditional

variable {Ω : Type*} [MeasurableSpace Ω]

theorem pairing_measurable (f : ℝ →ᵇ ℝ) :
    Measurable (fun μ : FiniteMeasure ℝ => ∫ y, f y ∂μ) := by
  have h : Measurable (fun μ : FiniteMeasure ℝ => μ.toMeasure) := measurable_subtypeVal
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f.integrable _)]
  exact ((Measure.measurable_lintegral f.continuous.measurable.ennreal_ofReal).comp h).ennreal_toReal.sub
    ((Measure.measurable_lintegral f.continuous.measurable.neg.ennreal_ofReal).comp h).ennreal_toReal

theorem right_joint {g : ℝ≥0 → Ω → ℝ} (hg : ∀ t, Measurable (g t))
    (hc : ∀ ω, IsRightContinuous (fun t => g t ω)) :
    Measurable (fun p : Ω × ℝ => g p.2.toNNReal p.1) := by
  let step (n : ℕ) (p : Ω × ℝ) :=
    g (((⌈(p.2.toNNReal : ℝ) * n⌉₊ : ℝ) / n).toNNReal) p.1
  have hm (n : ℕ) : Measurable (step n) := by
    have h : Measurable (fun p : Ω × ℕ => g ((p.2 : ℝ) / n).toNNReal p.1) :=
      measurable_from_prod_countable_left fun k => hg ((k : ℝ) / n).toNNReal
    exact h.comp (measurable_fst.prodMk (Nat.measurable_ceil.comp
      ((NNReal.continuous_coe.measurable.comp
        (continuous_real_toNNReal.measurable.comp measurable_snd)).mul measurable_const)))
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro p
  let t := p.2.toNNReal
  apply (continuousWithinAt_Ioi_iff_Ici.mp (hc p.1 t)).tendsto.comp
    (f := fun n : ℕ => ((⌈(t : ℝ) * n⌉₊ : ℝ) / n).toNNReal)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h := (tendsto_nat_ceil_mul_div_atTop t.coe_nonneg).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Real.toNNReal_coe] using (continuous_real_toNNReal.tendsto _).comp h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (Real.le_toNNReal_iff_coe_le (by positivity)).mpr ((le_div_iff₀ (by positivity : 0 < (n : ℝ))).mpr
      (Nat.le_ceil _))

theorem left_joint (X : ℝ≥0 → Ω → FiniteMeasure ℝ)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (fun t => X t ω)) (f : ℝ →ᵇ ℝ) :
    Measurable (fun p : Ω × ℝ =>
      ∫ y, f y ∂(FiniteMeasure.toMeasure (Function.leftLim (fun t => X t p.1) p.2.toNNReal))) := by
  let L := fun μ : FiniteMeasure ℝ => ∫ y, f y ∂μ
  have h := right_joint (g := fun t ω => L (X t ω))
    (fun t => (pairing_measurable f).comp (hm t))
    (fun ω => (hc ω).isRightContinuous.continuous_comp (FiniteMeasure.continuous_integral f))
  let step := fun (n : ℕ) (p : Ω × ℝ) => L (X (p.2 - 1 / (n : ℝ)).toNNReal p.1)
  have hstep (n : ℕ) : Measurable (step n) := h.comp
    (show Measurable (fun p : Ω × ℝ => (p.1,p.2 - 1 / (n : ℝ))) by fun_prop)
  apply measurable_of_tendsto_metrizable hstep
  apply tendsto_pi_nhds.mpr
  intro p
  by_cases hp : p.2 ≤ 0
  · have he (n : ℕ) : (p.2 - 1 / (n : ℝ)).toNNReal = 0 :=
      Real.toNNReal_of_nonpos (sub_nonpos.mpr (hp.trans (by positivity)))
    simp only [step, he, Real.toNNReal_of_nonpos hp, leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from isBot_bot)]
    exact tendsto_const_nhds
  have ht : Tendsto (fun n : ℕ => (p.2 - 1 / (n : ℝ)).toNNReal) atTop (𝓝[<] p.2.toNNReal) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht' := tendsto_const_nhds (x := p.2) |>.sub
        (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
      rw [sub_zero] at ht'
      exact (continuous_real_toNNReal.tendsto _).comp ht'
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (Real.toNNReal_lt_toNNReal_iff (lt_of_not_ge hp)).mpr (sub_lt_self _ (by positivity))
  exact ((FiniteMeasure.continuous_integral f).tendsto _).comp
    (((hc p.1).tendsto_nhdsLT_leftLim _).comp ht)

theorem measurable_jumps (X : ℝ≥0 → Ω → FiniteMeasure ℝ)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (fun t => X t ω)) :
    MeasurableSet {p : Ω × ℝ |
      Function.leftLim (fun t => X t p.1) p.2.toNNReal ≠ X p.2.toNNReal p.1} := by
  obtain ⟨f,sep⟩ := separating_tests
  let L := fun n (μ : FiniteMeasure ℝ) => ∫ y, f n y ∂μ
  have he : {p : Ω × ℝ | Function.leftLim (fun t => X t p.1) p.2.toNNReal ≠ X p.2.toNNReal p.1} =
      (⋂ n : ℕ, {p : Ω × ℝ | L n (Function.leftLim (fun t => X t p.1) p.2.toNNReal) =
        L n (X p.2.toNNReal p.1)})ᶜ := by
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iInter, ne_eq]
    exact not_congr ⟨fun h n => congrArg (L n) h, sep _ _⟩
  rw [he]
  apply MeasurableSet.compl
  refine MeasurableSet.iInter fun n => measurableSet_eq_fun (left_joint X hm hc (f n)) ?_
  exact right_joint (g := fun t ω => L n (X t ω))
    (fun t => (pairing_measurable (f n)).comp (hm t))
    (fun ω => (hc ω).isRightContinuous.continuous_comp (FiniteMeasure.continuous_integral (f n)))


/-- A measurable version, with one common exceptional set for all times. -/
theorem cadlag_version (P : Measure Ω) (X : ℝ≥0 → Ω → FiniteMeasure ℝ)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) :
    ∃ Y : ℝ≥0 → Ω → FiniteMeasure ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ ω, IsCadlag (fun t => Y t ω)) ∧ ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω := by
  classical
  obtain ⟨s,hs,hms,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  refine ⟨fun t ω => if ω ∈ s then 0 else X t ω,
    fun t => Measurable.ite hms measurable_const (hm t), ?_, ?_⟩
  · intro ω
    by_cases h : ω ∈ s
    · simpa only [h, ite_true] using
        (IsCadlag.const (X := ℝ≥0) (c := (0 : FiniteMeasure ℝ)))
    · simpa only [h, ite_false] using (show IsCadlag (fun t => X t ω) from
        by_contra fun hn => h (hs hn))
  · have h : ∀ᵐ ω ∂P, ω ∉ s := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
    filter_upwards [h] with ω hw t using ite_eq_right hw

theorem jump_null (P : Measure Ω) [SFinite P] (X : ℝ≥0 → Ω → FiniteMeasure ℝ)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) :
    ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      Function.leftLim (fun t => X t p.1) p.2.toNNReal = X p.2.toNNReal p.1 := by
  obtain ⟨Y,hY,hy,he⟩ := cadlag_version P X hm hc
  obtain ⟨f,sep⟩ := separating_tests
  have h : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      Function.leftLim (fun t => Y t p.1) p.2.toNNReal = Y p.2.toNNReal p.1 := by
    rw [Measure.ae_prod_iff_ae_ae (by simpa [Set.compl_ofPred] using (measurable_jumps Y hY hy).compl)]
    filter_upwards with ω
    have hj := (countable_measure_jumps f sep (hy ω)).image NNReal.toReal
    filter_upwards [ae_restrict_of_ae (hj.ae_notMem volume), ae_restrict_mem measurableSet_Ioi]
      with s hs hpos
    exact by_contra fun hn => hs ⟨s.toNNReal, hn, Real.coe_toNNReal _ (mem_Ioi.mp hpos).le⟩
  filter_upwards [h, Measure.quasiMeasurePreserving_fst.ae he] with p hp he'
  simpa only [he'] using hp

end G17Closed.Conditional
