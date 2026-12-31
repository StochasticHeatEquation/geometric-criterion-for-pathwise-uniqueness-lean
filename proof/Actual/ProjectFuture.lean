import Actual.WhiteSplit
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} {G H J L : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory
variable [IsProbabilityMeasure P]

omit m in
theorem sup_induction {C : Set Ω → Prop}
    (zero : C ∅)
    (base : ∀ A B, MeasurableSet[G] A → MeasurableSet[H] B → C (A ∩ B))
    (neg : ∀ A, MeasurableSet[G ⊔ H] A → C A → C Aᶜ)
    (many : ∀ f : ℕ → Set Ω, Pairwise (Function.onFun Disjoint f) →
      (∀ i, MeasurableSet[G ⊔ H] (f i)) → (∀ i, C (f i)) → C (⋃ i, f i)) :
    ∀ A, MeasurableSet[G ⊔ H] A → C A := by
  let U : Set (Set Ω) := {s | ∃ A B, MeasurableSet[G] A ∧ MeasurableSet[H] B ∧ A ∩ B = s}
  have he : G ⊔ H = MeasurableSpace.generateFrom U := by
    apply le_antisymm
    · apply sup_le
      · exact fun A h => MeasurableSpace.measurableSet_generateFrom
          (show A ∈ U from ⟨A,univ,h,MeasurableSet.univ,inter_univ _⟩)
      · exact fun B h => MeasurableSpace.measurableSet_generateFrom
          (show B ∈ U from ⟨univ,B,MeasurableSet.univ,h,univ_inter _⟩)
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨A,B,h,k,rfl⟩
    exact MeasurableSet.inter ((show G ≤ G ⊔ H from le_sup_left) _ h)
      ((show H ≤ G ⊔ H from le_sup_right) _ k)
  have hp : IsPiSystem U := by
    rintro _ ⟨A,B,h,k,rfl⟩ _ ⟨D,E,u,v,rfl⟩ _
    exact ⟨_,_,h.inter u,k.inter v,inter_inter_inter_comm _ _ _ _⟩
  refine MeasurableSpace.induction_on_inter (C:=fun s _ => C s) he hp zero ?_ neg many
  rintro _ ⟨A,B,h,k,rfl⟩
  exact base A B h k

omit [IsProbabilityMeasure P] in
theorem factor_integral (hj : J ≤ m) (hh : H ≤ m) (hi : Indep J H P)
    {g : Ω → ℝ} (hg : Measurable[J] g)
    {A B : Set Ω} (ha : MeasurableSet[J] A) (hb : MeasurableSet[H] B) :
    (∫ ω in A ∩ B, g ω ∂P) = (∫ ω in A, g ω ∂P) * P.real B := by
  have hu := hg.indicator ha
  have hv : Measurable[H] (B.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hb
  have h : IndepFun (A.indicator g) (B.indicator (fun _ => (1:ℝ))) P :=
    indep_of_indep_of_le hi hu.comap_le hv.comap_le
  have he := h.integral_mul_eq_mul_integral
    (hu.mono hj le_rfl).aestronglyMeasurable (hv.mono hh le_rfl).aestronglyMeasurable
  rw [integral_indicator (hj _ ha),integral_indicator (hh _ hb),setIntegral_const,smul_eq_mul,mul_one] at he
  rw [← he,← integral_indicator ((hj _ ha).inter (hh _ hb))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [indicator,hx,hy]

theorem project_future (hj : J ≤ m) (hh : H ≤ m) (hi : Indep J H P)
    (hg : G ≤ J) (hgl : G ≤ L) (hl : L ≤ m) (hs : L ≤ aug P (G ⊔ H))
    {g : Ω → ℝ} (hm : Measurable[J] g) (hf : Integrable g P) :
    P[g | G] =ᵐ[P] P[g | L] := by
  have hgm := hg.trans hj
  have hs' := sup_le hgm hh
  let r := P[g | G]
  have hr : Measurable[G] r := stronglyMeasurable_condExp.measurable
  have hir : Integrable r P := integrable_condExp
  apply ae_eq_condExp_of_forall_setIntegral_eq hl hf (fun _ _ _ => hir.integrableOn) _
    ((hr.mono hgl le_rfl).stronglyMeasurable.aestronglyMeasurable)
  intro S hS _
  obtain ⟨U,hU,he⟩ := hs _ hS
  rw [setIntegral_congr_set he,setIntegral_congr_set he]
  refine sup_induction (G:=G) (H:=H)
    (C:=fun A => (∫ x in A, r x ∂P) = ∫ x in A, g x ∂P)
    (by simp) ?_ ?_ ?_ U hU
  · intro A B ha hb
    rw [factor_integral hj hh hi (hr.mono hg le_rfl) (hg _ ha) hb,
      factor_integral hj hh hi hm (hg _ ha) hb]
    exact congrArg (· * P.real B) (setIntegral_condExp hgm hf ha)
  · intro A ha h
    rw [setIntegral_compl (hs' _ ha) hir,setIntegral_compl (hs' _ ha) hf,h]
    exact congrArg (· - ∫ x in A, g x ∂P) (integral_condExp hgm)
  intro f hd hfm he'
  rw [integral_iUnion (fun i => hs' _ (hfm i)) hd hir.integrableOn,
    integral_iUnion (fun i => hs' _ (hfm i)) hd hf.integrableOn]
  exact tsum_congr he'

end SHEClosed.Actual.Tight
