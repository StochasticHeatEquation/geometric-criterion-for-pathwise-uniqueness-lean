import Unified.CoupleProductBase

/-! Complete the mixed joining before mapping its second coordinate back
to the original measurable space. This needs no regular conditional law
on the completed space itself. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Unified.Couple


variable {Ω β γ : Type*} [m : MeasurableSpace Ω] [MeasurableSpace β]
    [n : MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {Z : Ω → γ}

theorem joined [StandardBorelSpace β] [Nonempty β] (hy : Measurable Y) (hz : Measurable Z)
    {g : β → Ω} (hg : NullMeasurable g (P.map Y)) (hinv : Function.LeftInverse g Y) :
    ∃ Q : Measure (Ω × Ω), IsProbabilityMeasure Q ∧
    ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Q.real (A ×ˢ B) = ∫ ω in A, P[B.indicator (fun _ => (1:ℝ)) | n.comap Z] ω ∂P := by
  obtain ⟨R,hR,hsnd,he⟩ := on_core (P:=P) hy hz
  have hpre {B C : Set β} (heq : B =ᵐ[P.map Y] C) :
      Prod.snd ⁻¹' B =ᵐ[R] Prod.snd ⁻¹' C := by
    rw [← hsnd] at heq
    exact ae_of_ae_map measurable_snd.aemeasurable heq
  have h2 : NullMeasurable (fun p : Ω × β => g p.2) R := by
    intro B hB
    exact (measurable_snd (measurableSet_toMeasurable (P.map Y) (g ⁻¹' B))).nullMeasurableSet.congr
      (hpre (hg hB).toMeasurable_ae_eq)
  have h1 : NullMeasurable (Prod.fst : Ω × β → Ω) R := measurable_fst.nullMeasurable
  let J : NullMeasurableSpace (Ω × β) R → Ω × Ω := fun p => (p.1, g p.2)
  have hJ : Measurable J := h1.measurable'.prodMk h2.measurable'
  have hprob : IsProbabilityMeasure R.completion := ⟨measure_univ (μ:=R)⟩
  refine ⟨R.completion.map J, (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).mpr hprob,?_⟩
  intro A B hA hB
  let C := toMeasurable (P.map Y) (g ⁻¹' B)
  have hC : MeasurableSet C := measurableSet_toMeasurable _ _
  have hCB : C =ᵐ[P.map Y] g ⁻¹' B := (hg hB).toMeasurable_ae_eq
  have hr : (R.completion.map J) (A ×ˢ B) = R (A ×ˢ C) := by
    rw [Measure.map_apply hJ (hA.prod hB)]
    change R (A ×ˢ (g ⁻¹' B)) = R (A ×ˢ C)
    apply measure_congr
    filter_upwards [hpre hCB] with p hp
    exact and_congr_right fun _ => hp.symm
  rw [measureReal_def,hr,← measureReal_def,he A C hA hC]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  apply condExp_congr_ae
  filter_upwards [ae_of_ae_map hy.aemeasurable hCB] with ω hω
  change (Y ω ∈ C) ↔ (g (Y ω) ∈ B) at hω
  rw [hinv ω] at hω
  by_cases ho : ω ∈ B <;> simp [ho, hω]

theorem core_standard {Ω : Type*} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) : Core P :=
  ⟨m,le_rfl,inferInstance,fun _ h => h.nullMeasurableSet⟩

theorem product_exists {Ω : Type*} {N : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : N ≤ m) (hc : Core P) :
    ∃ R : Measure (Ω × Ω), IsProbabilityMeasure R ∧
    ∀ A B : Set Ω, MeasurableSet[m] A → MeasurableSet[m] B →
      R.real (A ×ˢ B) = ∫ ω in A, P[B.indicator (fun _ => (1:ℝ)) | N] ω ∂P := by
  obtain ⟨m₀,hle,hs,hnull⟩ := hc
  have hg : @NullMeasurable Ω Ω m₀ m id (P.trim hle) := fun S hS => hnull S hS
  rw [trim_eq_map hle] at hg
  have hh := @joined Ω Ω Ω m m₀ N P _ id id hs (nonempty_of_isProbabilityMeasure (m0:=m) P)
    (measurable_id'' hle) (measurable_id'' hn) id hg (fun _ => rfl)
  rw [MeasurableSpace.comap_id] at hh
  exact hh

end Unified.Couple
#print axioms Unified.Couple.product_exists
#print axioms Unified.Couple.core_standard
