import Actual.WhiteSections
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable [IsProbabilityMeasure P] (W : WhiteNoise P F)
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {J : Filtration ℝ≥0 l} (V : WhiteNoise Q J)
variable {X : Λ → State} (hx : Measurable X) (hv : ∀ t, now X t ≤ J t)
variable [F.IsComplete P] [F.IsRightContinuous]

include hx hv in
theorem section_right (t : ℝ≥0) {S : Set (Ω × State)}
    (hs : MeasurableSet[joined (coupled W V X) F t] S) :
    Measurable[F t] (fun ω => joinedKernel W V X ω (Prod.mk ω ⁻¹' S)) := by
  have hl (s : ℝ≥0) (h : t < s) :
      ∃ A, MeasurableSet[plain F s] A ∧ S =ᵐ[coupled W V X] A := by
    have he : joined (coupled W V X) F t ≤
        aug (extended (coupled W V X)) (combined (coupled W V X) F s) := by
      unfold joined usual
      rw [Filtration.rightCont_eq]
      exact iInf_le_of_le s (iInf_le_of_le h le_rfl)
    exact he _ hs
  intro C hc
  apply @Filtration.IsRightContinuous.RC _ _ _ _ F _ t
  rw [Filtration.rightCont_eq]
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro s
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro h
  obtain ⟨A,ha,he⟩ := hl s h
  have he' : (fun ω => joinedKernel W V X ω (Prod.mk ω ⁻¹' S)) =ᵐ[P]
      (fun ω => joinedKernel W V X ω (Prod.mk ω ⁻¹' A)) := by
    filter_upwards [Measure.ae_ae_of_ae_compProd he] with ω hw
    exact measure_congr hw
  exact ((aug_meas (section_meas W V hx hv s A ha) he').mono (aug_filter F s) le_rfl) hc

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem cut_expect {t : ℝ≥0} {D : Set Ω} (hd : MeasurableSet[futureNoise W.value t] D)
    {g : Ω → ℝ≥0∞} (hg : Measurable[F t] g) :
    (∫⁻ ω in D, g ω ∂P) = (∫⁻ ω, g ω ∂P) * P D := by
  have hm := hg.mono (F.le _) le_rfl
  have he := old_factor (F.le t) (W.future t) MeasurableSet.univ hd hg
  rw [univ_inter,Measure.restrict_univ] at he
  have he' := congrArg (fun M : Measure ℝ≥0∞ => ∫⁻ y, y ∂M) he
  change (∫⁻ y, y ∂(P.restrict D).map g) = ∫⁻ y, y ∂(P D • P.map g) at he'
  rw [lintegral_smul_measure,lintegral_map measurable_id' hm,
    lintegral_map measurable_id' hm,smul_eq_mul,mul_comm] at he'
  exact he'

include hx hv in
theorem section_factor (t : ℝ≥0) {A : Set (Ω × State)}
    (ha : MeasurableSet A) (hc : MeasurableSet[joined (coupled W V X) F t] A)
    {D : Set Ω} (hd : MeasurableSet[futureNoise W.value t] D) :
    coupled W V X (A ∩ Prod.fst ⁻¹' D) = coupled W V X A * P D := by
  have hm := white_future_le W t _ hd
  have he (ω : Ω) : joinedKernel W V X ω (Prod.mk ω ⁻¹' (A ∩ Prod.fst ⁻¹' D)) =
      D.indicator (fun ω => joinedKernel W V X ω (Prod.mk ω ⁻¹' A)) ω := by
    by_cases h : ω ∈ D
    · rw [indicator_of_mem h]
      congr 1
      ext z
      simp [h]
    rw [indicator_of_notMem h,show Prod.mk ω ⁻¹' (A ∩ Prod.fst ⁻¹' D) = ∅ by ext z;simp [h],measure_empty]
  rw [coupled,Measure.compProd_apply (ha.inter (measurable_fst hm)),Measure.compProd_apply ha]
  simp_rw [he]
  rw [lintegral_indicator hm]
  exact cut_expect W hd (section_right W V hx hv t hc)

end SHEClosed.Actual.Tight
