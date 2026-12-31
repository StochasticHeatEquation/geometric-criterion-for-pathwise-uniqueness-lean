import Actual.SeriesNoise
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]
variable [IsProbabilityMeasure P] (W : WhiteNoise P F)
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {J : Filtration ℝ≥0 l} (V : WhiteNoise Q J)
variable {X : Λ → Bundle I} (hx : Measurable X) (hv : ∀ t, jointPast X t ≤ J t)
variable [F.IsComplete P] [F.IsRightContinuous]

include hx hv in
theorem section_right (t : ℝ≥0) {S : Set (Ω × Bundle I)}
    (hs : MeasurableSet[jointFiltration (coupled W V X) F t] S) :
    Measurable[F t] (fun ω => familyKernel W V X ω (Prod.mk ω ⁻¹' S)) := by
  have hl (s : ℝ≥0) (h : t < s) :
      ∃ A, MeasurableSet[plain I F s] A ∧ S =ᵐ[coupled W V X] A := by
    have he : jointFiltration (coupled W V X) F t ≤
        aug (enlarged (coupled W V X)) (united (coupled W V X) F s) := by
      unfold jointFiltration usual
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
  have he' : (fun ω => familyKernel W V X ω (Prod.mk ω ⁻¹' S)) =ᵐ[P]
      (fun ω => familyKernel W V X ω (Prod.mk ω ⁻¹' A)) := by
    filter_upwards [Measure.ae_ae_of_ae_compProd he] with ω hw
    exact measure_congr hw
  exact ((aug_meas (section_meas W V hx hv s A ha) he').mono (aug_filter F s) le_rfl) hc

include hx hv in
theorem section_factor (t : ℝ≥0) {A : Set (Ω × Bundle I)}
    (ha : MeasurableSet A) (hc : MeasurableSet[jointFiltration (coupled W V X) F t] A)
    {D : Set Ω} (hd : MeasurableSet[futureNoise W.value t] D) :
    coupled W V X (A ∩ Prod.fst ⁻¹' D) = coupled W V X A * P D := by
  have hm := white_future_le W t _ hd
  have he (ω : Ω) : familyKernel W V X ω (Prod.mk ω ⁻¹' (A ∩ Prod.fst ⁻¹' D)) =
      D.indicator (fun ω => familyKernel W V X ω (Prod.mk ω ⁻¹' A)) ω := by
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

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem coupled_fst : (coupled W V X).map Prod.fst = P := Measure.fst_compProd _ _

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem coupled_preserves : MeasurePreserving (old (coupled W V X))
    (enlarged (coupled W V X)) P := keeps (coupled_fst W V)

include hx hv in
theorem coupled_indep (t : ℝ≥0) :
    Indep (jointFiltration (coupled W V X) F t)
      ((futureNoise W.value t).comap (old (coupled W V X))) (enlarged (coupled W V X)) := by
  rw [Indep_iff]
  rintro S _ hs ⟨D,hd,rfl⟩
  let M := coupled W V X
  have hn : NullMeasurableSet (show Set (Ω × Bundle I) from S) M := (jointFiltration M F).le t S hs
  obtain ⟨A,ha,he⟩ := hn
  have he' : S =ᵐ[enlarged M] (show Set (Enlarged M) from A) := he
  have hc : MeasurableSet[jointFiltration M F t] A :=
    (aug_filter (P:=enlarged M) (jointFiltration M F) t) _ ⟨S,hs,he'.symm⟩
  have hd' := white_future_le W t _ hd
  have hd'' : old M ⁻¹' D =ᵐ[enlarged M] old M ⁻¹' D := ae_of_all _ fun _ => Iff.rfl
  have heD : enlarged M (old M ⁻¹' D) = P D :=
    (Measure.map_apply (μ:=enlarged M) (meas_old M) hd').symm.trans
      (DFunLike.congr_fun (coupled_preserves W V (X:=X)).map_eq D)
  rw [measure_congr (he'.inter hd''),measure_congr he',heD]
  exact section_factor W V hx hv t ha hc hd

include hx hv in
def carry_white : WhiteNoise (enlarged (coupled W V X)) (jointFiltration (coupled W V X) F) where
  value A := W.value A ∘ old (coupled W V X)
  measurable A := (W.measurable A).comp (meas_old _)
  gaussian n A c := by
    obtain ⟨v,he,hl⟩ := W.gaussian n A c
    refine ⟨v,he,?_⟩
    change (enlarged (coupled W V X)).map
      ((fun ω => ∑ i, c i * W.value (A i) ω) ∘ old (coupled W V X)) = _
    have hm : Measurable (fun ω => ∑ i, c i * W.value (A i) ω) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (W.measurable _)
    rw [← Measure.map_map hm (meas_old _),(coupled_preserves W V).map_eq,hl]
  past t A ha := (W.past t A ha).comp (Measurable.of_comap_le (embed_old _ F t))
  future t := by
    have h := coupled_indep W V hx hv t
    unfold futureNoise at h ⊢
    rw [MeasurableSpace.comap_iSup] at h
    simp_rw [MeasurableSpace.comap_comp] at h
    exact h
end SHEClosed.Actual.Tight.Series
