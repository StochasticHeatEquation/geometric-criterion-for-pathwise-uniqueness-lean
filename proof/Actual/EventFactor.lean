import Actual.EventLimit
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} {V W : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open TopologicalSpace ProbabilityTheory
variable {U E : Type*} [TopologicalSpace U] [MetrizableSpace U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [TopologicalSpace E] [MetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [IsProbabilityMeasure P] {G : Ω → U}
variable {X : ℕ → Ω → E} {Q : Measure (Ω × E)}
  [IsProbabilityMeasure Q] {f : E → U}

omit [TopologicalSpace U] [MetrizableSpace U] [SecondCountableTopology U] [BorelSpace U] [IsProbabilityMeasure P] in
theorem old_factor (hv : V ≤ m) (hi : Indep V W P)
    {A D : Set Ω} (ha : MeasurableSet[V] A) (hd : MeasurableSet[W] D)
    {g : Ω → U} (hg : Measurable[V] g) :
    (P.restrict (A ∩ D)).map g = P D • (P.restrict A).map g := by
  rw [Indep_iff] at hi
  ext B hb
  have hm := hg.mono hv le_rfl
  rw [smul_apply,Measure.map_apply hm hb,Measure.map_apply hm hb,
    Measure.restrict_apply (hm hb),Measure.restrict_apply (hm hb),← inter_assoc,
    hi _ _ ((hg hb).inter ha) hd,smul_eq_mul,mul_comm]

omit [SecondCountableTopology U] [MetrizableSpace E] [SecondCountableTopology E] in
theorem rel_factor (hv : V ≤ m) (hw : W ≤ m) (hi : Indep V W P)
    (hr : Relative P X Q) (hf : Continuous f) (hx : ∀ n, Measurable[V] (f ∘ X n))
    {A D : Set Ω} (ha : MeasurableSet[V] A) (hd : MeasurableSet[W] D) :
    (Q.restrict (Prod.fst ⁻¹' (A ∩ D))).map (f ∘ Prod.snd) =
      P D • (Q.restrict (Prod.fst ⁻¹' A)).map (f ∘ Prod.snd) := by
  let L : FiniteMeasure U := ⟨(Q.restrict (Prod.fst ⁻¹' (A ∩ D))).map (f ∘ Prod.snd),inferInstance⟩
  let R : FiniteMeasure U := ⟨P D • (Q.restrict (Prod.fst ⁻¹' A)).map (f ∘ Prod.snd),
    ⟨by rw [smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩⟩
  suffices L = R from congrArg FiniteMeasure.toMeasure this
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro g
  change (∫ x, g x ∂(Q.restrict (Prod.fst ⁻¹' (A ∩ D))).map (f ∘ Prod.snd)) =
    ∫ x, g x ∂(P D • (Q.restrict (Prod.fst ⁻¹' A)).map (f ∘ Prod.snd))
  have hm := hf.measurable.comp (show Measurable (Prod.snd : Ω × E → E) from measurable_snd)
  rw [integral_smul_measure,integral_map hm.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map hm.aemeasurable g.continuous.aestronglyMeasurable]
  let u := g.compContinuous ⟨f,hf⟩
  apply tendsto_nhds_unique (hr _ ((hv A ha).inter (hw D hd)) u)
  apply ((hr A (hv A ha) u).const_smul (P D).toReal).congr'
  filter_upwards with n
  have hx' := (hx n).mono hv le_rfl
  have he := congrArg (fun M : Measure U => ∫ x, g x ∂M) (old_factor hv hi ha hd (hx n))
  rw [integral_smul_measure,integral_map hx'.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map hx'.aemeasurable g.continuous.aestronglyMeasurable] at he
  exact he.symm

omit [SecondCountableTopology U] [MetrizableSpace E] [SecondCountableTopology E] in
theorem rel_indep (hv : V ≤ m) (hw : W ≤ m) (hi : Indep V W P)
    (hr : Relative P X Q) (hq : Q.map Prod.fst = P)
    (hf : Continuous f) (hx : ∀ n, Measurable[V] (f ∘ X n)) :
    Indep (V.comap Prod.fst ⊔ MeasurableSpace.comap (f ∘ Prod.snd) inferInstance)
      (W.comap Prod.fst) Q := by
  let g : Ω × E → U := f ∘ Prod.snd
  have hg : Measurable g := hf.measurable.comp measurable_snd
  let C : Set (Set (Ω × E)) :=
    {s | ∃ A B, MeasurableSet[V] A ∧ MeasurableSet B ∧ Prod.fst ⁻¹' A ∩ g ⁻¹' B = s}
  let R : Set (Set (Ω × E)) := {s | MeasurableSet[W.comap Prod.fst] s}
  have hc : ∀ s ∈ C, MeasurableSet s := by
    rintro _ ⟨A,B,ha,hb,rfl⟩
    exact (measurable_fst (hv A ha)).inter (hg hb)
  have he : ∀ s ∈ R, MeasurableSet s := by
    rintro _ ⟨A,ha,rfl⟩
    exact measurable_fst (hw A ha)
  have hp : IsPiSystem C := by
    rintro _ ⟨A,B,ha,hb,rfl⟩ _ ⟨A',B',ha',hb',rfl⟩ _
    refine ⟨A ∩ A',B ∩ B',ha.inter ha',hb.inter hb',?_⟩
    rw [preimage_inter,preimage_inter]
    exact inter_inter_inter_comm _ _ _ _
  have hd : IsPiSystem R := by
    intro s hs t ht _
    change MeasurableSet[W.comap Prod.fst] (s ∩ t)
    exact MeasurableSet.inter hs ht
  have hfac : IndepSets C R Q := by
    rw [IndepSets_iff]
    rintro _ _ ⟨A,B,ha,hb,rfl⟩ ⟨D,hD,rfl⟩
    have h := DFunLike.congr_fun (rel_factor hv hw hi hr hf hx ha hD) B
    rw [smul_apply,smul_eq_mul,Measure.map_apply hg hb,Measure.map_apply hg hb,
      Measure.restrict_apply (hg hb),Measure.restrict_apply (hg hb),preimage_inter] at h
    rw [← Measure.map_apply (μ:=Q) measurable_fst (hw D hD),hq,mul_comm,
      inter_comm (Prod.fst ⁻¹' A) (g ⁻¹' B),inter_assoc]
    exact h
  refine indep_of_indep_of_le (IndepSets.indep' hc he hp hd hfac) (sup_le ?_ ?_)
    (fun _ hs => MeasurableSpace.measurableSet_generateFrom (show _ ∈ R from hs))
  · rintro _ ⟨A,ha,rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom (show _ ∈ C from
      ⟨A,univ,ha,MeasurableSet.univ,by rw [preimage_univ,inter_univ]⟩)
  · rintro _ ⟨B,hb,rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom (show _ ∈ C from
      ⟨univ,B,MeasurableSet.univ,hb,by rw [preimage_univ,univ_inter]⟩)

end SHEClosed.Actual.Tight
