import DotBias6.WhiteFinite

open Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω}
  [IsProbabilityMeasure P] {T : ℝ≥0} {Z : ℝ≥0 → Ω → ℝ}
  {K : Theory05.Walsh.Field Ω} {τ : Ω → WithTop ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem spatial_pred (p : PredictableField F K) :
    Measurable[F.predictable] (fun z : ℝ≥0 × Ω =>
      ∫⁻ y : ℝ, ‖K z.1 z.2 y ^ 2‖ₑ) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact (p.pow_const 2).eNorm.lintegral_prod_right'

omit [IsProbabilityMeasure P] in
theorem pred_section {U : ℝ≥0 × Ω → ℝ≥0∞}
    (p : Measurable[F.predictable] U) (s : ℝ≥0) :
    Measurable[F s] (fun ω => U (s,ω)) := by
  let : MeasurableSpace Ω := F s
  let r : Iic s := ⟨s,mem_Iic.mpr le_rfl⟩
  exact p.comp ((measurable_inclusion_predictable (𝓕 := F) (i := s)).comp
    (measurable_prodMk_left (x := r)))

theorem continuous_clock_project (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (T : ℝ≥0) {U : ℝ≥0 × Ω → ℝ≥0∞} (p : Measurable[F.predictable] U) :
    (∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) T, U (s.toNNReal,ω)) ∂Bias.law P Z T) =
      ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) T, ENNReal.ofReal (Z s.toNNReal ω) * U (s.toNNReal,ω)) ∂P := by
  letI : IsProbabilityMeasure (Bias.law P Z T) := Bias.probability hm hn h0 T
  let w := fun z : Ω × ℝ => (z.2.toNNReal,z.1)
  have hw : @Measurable _ _ _ F.predictable w :=
    ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst).mono
      le_rfl (predictable_le_ambient F)
  have hx : Measurable (fun z : Ω × ℝ => U (z.2.toNNReal,z.1)) :=
    p.comp hw
  have hu := (upperLeft_pred (Z:=Z) (F:=F) (fun t => (hm.1 t).measurable)).comp hw
  have hal {ω} (h : Continuous (fun t => Z t ω)) {s : ℝ} (h' : 0 < s) :
      upperLeft Z (s.toNNReal,ω) = ENNReal.ofReal (Z s.toNNReal ω) := by
    have hs' := Real.toNNReal_pos.mpr h'
    have : (𝓝[<] s.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs'⟩
    rw [upperLeft_eq h.isCadlag hs',leftLim_eq_of_tendsto
      ((h.tendsto _).mono_left nhdsWithin_le_nhds)]
  refine Eq.trans ?_ (show (∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) T,
      upperLeft Z (s.toNNReal,ω) * U (s.toNNReal,ω)) ∂P) = _ from ?_)
  · conv_lhs => rw [lintegral_lintegral_swap hx.aemeasurable]
    conv_rhs => rw [lintegral_lintegral_swap (hu.mul hx).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
    have hst : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr h.2
    rw [Bias.project hm hn hst (f:=fun ω => U (s.toNNReal,ω))
      (pred_section p _)]
    apply lintegral_congr_ae
    filter_upwards [hc] with ω hω
    rw [hal hω h.1]
  · apply lintegral_congr_ae
    filter_upwards [hc] with ω hω
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
    rw [hal hω h.1]

theorem stopped_clock_project (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (p : PredictableField F K) (hs : IsStoppingTime F τ)
    (ht : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) :
    (∫⁻ ω, stoppedValue (pathEnergy K) τ ω ∂Bias.law P Z T) =
      ∫⁻ ω, (∫⁻ s in Ioc (0:ℝ) T, ENNReal.ofReal (Z s.toNNReal ω) *
        spatialEnergy (stopField τ K) ω s) ∂P := by
  have hz : stoppedValue (pathEnergy K) τ = pathEnergy (stopField τ K) T := by
    rw [pathEnergy_stopField]
    exact funext fun ω => (stoppedProcess_eq_of_ge (ht ω)).symm
  rw [hz]
  let U := fun z : ℝ≥0 × Ω => ∫⁻ y : ℝ, ‖stopField τ K z.1 z.2 y ^ 2‖ₑ
  have hu : Measurable[F.predictable] U := spatial_pred (p.stopField hs)
  have he : spatialEnergy (stopField τ K) = fun ω s => U (s.toNNReal,ω) := rfl
  unfold pathEnergy
  rw [he]
  exact continuous_clock_project hm hn h0 hc T hu

#check @stopped_clock_project
#print axioms continuous_clock_project
#print axioms stopped_clock_project
end DotBias6
