import Unified.CoupleFiber
import Unified.CoupleDirac

/-! Read projected events from the first filtration using past noise. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
universe u v w
variable {Ω : Type u} {Δ : Type v} {Γ : Type w} {E : Type*}
    {H : MeasurableSpace Ω} {A B N : MeasurableSpace Δ}
    [m : MeasurableSpace Ω] [d : MeasurableSpace Δ] [c : MeasurableSpace Γ]
    [n : MeasurableSpace E] {P : Measure Ω} {Q : Measure Δ} {R : Measure Γ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {X : Γ → Ω} {Y : Γ → Δ} {L : Ω → E} {K : Δ → E}

variable {F : Filtration ℝ≥0 m} [F.IsComplete P]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] in
theorem Fiber.visible_event (j : Fiber P Q R L K X Y)
    {t : ℝ≥0} (hl : Measurable L)
    (hs : A.comap Y ≤ augment R ((F t).comap X))
    {T : Set Δ} (hc : Q[oneOn T | n.comap K] =ᵐ[Q] Q[oneOn T | A]) (ht : MeasurableSet T) :
    Visible R X (F t) (Y ⁻¹' T) := by
  have hm : Measurable[n.comap K] (Q[oneOn T | n.comap K]) :=
    stronglyMeasurable_condExp.measurable
  obtain ⟨k,hk,hke⟩ := hm.exists_eq_measurable_comp
  have he : Q[oneOn T | n.comap K] ∘ Y =ᵐ[R] (k ∘ L) ∘ X := by
    rw [hke]
    exact j.agree.mono fun z hz => congrArg k hz.symm
  refine ⟨k ∘ L,?_,(j.project _ ht).trans he⟩
  intro S hS
  obtain ⟨_,⟨U,hU,rfl⟩,hu⟩ :=
    hs _ ⟨_,(show Measurable[A] (Q[oneOn T | A]) from
      stronglyMeasurable_condExp.measurable) hS,rfl⟩
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) hU
  have h1 := (hk.comp hl) hS
  have h2 := F.le t _ hU
  rw [← j.left.map_eq]
  refine (ae_map_iff j.left.measurable.aemeasurable
    (show MeasurableSet {x | x ∈ (k ∘ L) ⁻¹' S ↔ x ∈ U} by
      rw [show {x | x ∈ (k ∘ L) ⁻¹' S ↔ x ∈ U} =
        ((k ∘ L) ⁻¹' S ∩ U) ∪ (((k ∘ L) ⁻¹' S)ᶜ ∩ Uᶜ) by ext; simp; tauto]
      exact (h1.inter h2).union (h1.compl.inter h2.compl))).mpr ?_
  filter_upwards [he,hu,j.right.quasiMeasurePreserving.ae hc] with z hz hu' hz'
  simp only [Function.comp_apply,mem_preimage] at *
  rwa [← hz, hz']

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem Fiber.visible (j : Fiber P Q R L K X Y)
    {t : ℝ≥0} (hl : Measurable L) (hb : B ≤ d)
    (hs : A.comap Y ≤ augment R ((F t).comap X))
    (hc : ∀ T, MeasurableSet[B] T → Q[oneOn T | n.comap K] =ᵐ[Q] Q[oneOn T | A])
    (S : Set Γ) (hS : MeasurableSet[(F t).comap X ⊔ B.comap Y] S) :
    Visible R X (F t) S := by
  refine visible_sup j.left.measurable
    ((MeasurableSpace.comap_mono (F.le t)).trans j.left.measurable.comap_le)
    ((MeasurableSpace.comap_mono hb).trans j.right.measurable.comap_le) ?_ S hS
  rintro _ _ ⟨U,hU,rfl⟩ ⟨T,hT,rfl⟩
  obtain ⟨g,hg,he⟩ := j.visible_event hl hs (hc T hT) (hb T hT)
  have hxp : MeasurableSet[m.comap X] (X ⁻¹' U) := ⟨U,F.le _ _ hU,rfl⟩
  have heq : oneOn (X ⁻¹' U ∩ Y ⁻¹' T) = (X ⁻¹' U).indicator (oneOn (Y ⁻¹' T)) := by
    ext z
    simp only [oneOn,Set.indicator]
    split_ifs <;> grind
  refine ⟨U.indicator g,hg.indicator hU,?_⟩
  rw [heq]
  refine (condExp_indicator (int_oneOn (j.right.measurable (hb _ hT))) hxp).trans ?_
  filter_upwards [he] with z hz
  simp only [Function.comp_apply] at *
  by_cases hu : X z ∈ U
  · rw [indicator_of_mem (show z ∈ X ⁻¹' U from hu),indicator_of_mem hu,hz]
  rw [indicator_of_notMem (show z ∉ X ⁻¹' U from hu),indicator_of_notMem hu]

end Unified.Couple
