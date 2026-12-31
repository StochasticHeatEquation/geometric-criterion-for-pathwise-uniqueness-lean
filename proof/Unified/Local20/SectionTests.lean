import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.Lindelof

/-! A single countable family of tests suffices for all integrable sections
of a jointly measurable field. The conditioning algebra itself can be large. -/
open MeasureTheory MeasurableSpace Set Filter Topology
noncomputable section
namespace Unified.Local20
open scoped ENNReal
variable {Ω Z : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace Z]

omit m in
private theorem countable_join (u : ℕ → MeasurableSpace Ω)
    (h : ∀ n, @CountablyGenerated Ω (u n)) : @CountablyGenerated Ω (⨆ n, u n) := by
  choose s hs he using fun n => (h n).isCountablyGenerated
  exact @CountablyGenerated.mk Ω (⨆ n, u n) ⟨⋃ n, s n, countable_iUnion hs,
    by simp_rw [he]; exact iSup_generateFrom s⟩

private theorem set_sections {s : Set (Ω × Z)} (h : MeasurableSet s) :
    ∃ u : MeasurableSpace Ω, u ≤ m ∧ @CountablyGenerated Ω u ∧
      ∀ z, MeasurableSet[u] {ω | (ω,z) ∈ s} := by
  induction s, h using induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty =>
    exact ⟨generateFrom ∅, generateFrom_le (by simp), @CountablyGenerated.mk Ω (generateFrom ∅) ⟨∅,countable_empty,rfl⟩, by simp⟩
  | basic s hs =>
    obtain ⟨A,hA,B,_,rfl⟩ := hs
    refine ⟨generateFrom {A}, generateFrom_le (by simpa using hA),
      @CountablyGenerated.mk Ω (generateFrom {A}) ⟨{A},countable_singleton _,rfl⟩, fun z => ?_⟩
    by_cases hz : z ∈ B
    · simpa [hz] using (measurableSet_generateFrom (show A ∈ ({A} : Set (Set Ω)) by simp))
    · simp [hz]
  | compl s _ ih =>
    obtain ⟨u,hu,hc,h⟩ := ih
    exact ⟨u,hu,hc,fun z => (h z).compl⟩
  | iUnion f _ _ ih =>
    choose u hu hc h using ih
    refine ⟨⨆ n, u n,iSup_le hu,countable_join u hc,fun z => ?_⟩
    simp only [mem_iUnion, ofPred_exists]
    exact MeasurableSet.iUnion fun n => (le_iSup u n : u n ≤ ⨆ i, u i) _ (h n z)

theorem section_algebra {X : Ω × Z → ℝ} (h : Measurable X) :
    ∃ u : MeasurableSpace Ω, u ≤ m ∧ @CountablyGenerated Ω u ∧
      ∀ z, Measurable[u] (fun ω => X (ω,z)) := by
  have hs := h.stronglyMeasurable
  clear h
  induction X, hs using StronglyMeasurable.induction with
  | @ind c s hs =>
    obtain ⟨u,hu,hc,he⟩ := set_sections hs
    refine ⟨u,hu,hc,fun z => ?_⟩
    convert (measurable_const (a := c)).indicator (he z) using 1
    ext ω
    simp [indicator]
  | add _ _ _ _ hf hg =>
    obtain ⟨u,hu,hc,hf⟩ := hf
    obtain ⟨v,hv,hd,hg⟩ := hg
    exact ⟨u ⊔ v,sup_le hu hv,hc.sup hd,fun z =>
      ((hf z).mono le_sup_left le_rfl).add ((hg z).mono le_sup_right le_rfl)⟩
  | lim _ _ ih ht =>
    choose u hu hc h using ih
    exact ⟨⨆ n, u n,iSup_le hu,countable_join u hc,fun z =>
      by
        let : MeasurableSpace Ω := ⨆ n, u n
        exact measurable_of_tendsto_metrizable (fun n => (h n z).mono (le_iSup u n) le_rfl)
          (tendsto_pi_nhds.mpr fun ω => ht (ω,z))⟩

private theorem countable_tests (P : Measure Ω) [IsFiniteMeasure P]
    {W : Type*} [MeasurableSpace W] [CountablyGenerated W]
    {Q : Measure W} [IsFiniteMeasure Q] {f : Ω → W} (hf : MeasurePreserving f P Q) :
    ∃ T : Set {G : Set Ω // MeasurableSet[m₀] G}, T.Countable ∧
      ∀ Y : W →₁[Q] ℝ, (∀ i ∈ T, (∫ ω in i.val, Y (f ω) ∂P) = 0) →
        ∀ G : Set Ω, MeasurableSet[m₀] G → (∫ ω in G, Y (f ω) ∂P) = 0 := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let U := fun i : {G : Set Ω // MeasurableSet[m₀] G} =>
    {Y : W →₁[Q] ℝ | (∫ ω in i.val, Y (f ω) ∂P) ≠ 0}
  have ho (i : {G : Set Ω // MeasurableSet[m₀] G}) : IsOpen (U i) := by
    have hm : Continuous (Lp.compMeasurePreserving f hf : (W →₁[Q] ℝ) → Ω →₁[P] ℝ) :=
      (Lp.isometry_compMeasurePreserving hf).continuous
    have he : Continuous (fun Y : W →₁[Q] ℝ => ∫ ω in i.val, Y (f ω) ∂P) := by
      apply ((continuous_setIntegral i.val).comp hm).congr
      intro Y
      exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_compMeasurePreserving Y hf))
    exact isOpen_ne_fun he continuous_const
  obtain ⟨T,hT,ht⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ i, U i)).elim_countable_subcover
    U ho subset_rfl
  refine ⟨T,hT,fun Y h G hG => ?_⟩
  by_contra hn
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht (mem_iUnion.mpr ⟨⟨G,hG⟩,hn⟩))
  obtain ⟨hit,hh⟩ := mem_iUnion.mp hi
  exact hh (h i hit)

theorem section_tests (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω × Z → ℝ} (h : Measurable X) :
    ∃ T : Set {G : Set Ω // MeasurableSet[m₀] G}, T.Countable ∧
      ∀ z, Integrable (fun ω => X (ω,z)) P →
        (∀ i ∈ T, (∫ ω in i.val, X (ω,z) ∂P) = 0) →
        ∀ G : Set Ω, MeasurableSet[m₀] G → (∫ ω in G, X (ω,z) ∂P) = 0 := by
  obtain ⟨u,hu,hc,hm⟩ := section_algebra h
  have hp : @MeasurePreserving Ω Ω m u id P (P.trim hu) := by
    have hm' : Measurable[m,u] (@id Ω) := fun _ hs => hu _ hs
    refine @MeasurePreserving.mk Ω Ω m u id P (P.trim hu) hm' ?_
    ext s hs
    rw [Measure.map_apply hm' hs, trim_measurableSet_eq hu hs, preimage_id]
  obtain ⟨T,hT,ht⟩ := @countable_tests Ω m₀ m P _ Ω u hc (P.trim hu) _ id hp
  refine ⟨T,hT,fun z hz h G hG => ?_⟩
  have hi := hz.trim hu (hm z).stronglyMeasurable
  have he (A : Set Ω) : (∫ ω in A, hi.toL1 _ (id ω) ∂P) = ∫ ω in A, X (ω,z) ∂P :=
    integral_congr_ae (ae_restrict_of_ae (ae_of_ae_trim hu hi.coeFn_toL1))
  rw [← he]
  exact ht _ (fun i hi => (he i.val).trans (h i hi)) G hG

end Unified.Local20

#check Unified.Local20.section_tests
#print axioms Unified.Local20.section_algebra
#print axioms Unified.Local20.section_tests
