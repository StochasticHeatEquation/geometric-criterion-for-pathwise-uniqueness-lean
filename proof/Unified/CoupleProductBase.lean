import Mathlib.Probability.Kernel.CondDistrib

/-! A standard Borel core may have additional measurable events provided
they differ from core events only on core null sets. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Unified.Couple

def Core {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  ∃ (m₀ : MeasurableSpace Ω) (hle : m₀ ≤ m), @StandardBorelSpace Ω m₀ ∧
    ∀ S : Set Ω, MeasurableSet[m] S → @NullMeasurableSet Ω m₀ S (P.trim hle)

theorem core_completion {Ω : Type*} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) : Core P.completion := by
  have hle : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) :=
    fun S hs => hs.nullMeasurableSet
  have he : P.completion.trim hle = P := by
    apply @Measure.ext Ω m
    intro S hS
    exact trim_measurableSet_eq (μ:=P.completion) hle hS
  refine ⟨m, hle, inferInstanceAs (@StandardBorelSpace Ω m),?_⟩
  intro S hS
  rw [he]
  exact hS

variable {Ω β γ : Type*} [m : MeasurableSpace Ω] [MeasurableSpace β]
    [n : MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {Z : Ω → γ}

theorem on_core [StandardBorelSpace β] [Nonempty β] (hy : Measurable Y) (hz : Measurable Z) :
    ∃ R : Measure (Ω × β), IsProbabilityMeasure R ∧ R.map Prod.snd = P.map Y ∧
    ∀ A : Set Ω, ∀ B : Set β, MeasurableSet A → MeasurableSet B →
      R.real (A ×ˢ B) =
        ∫ ω in A, P[(Y ⁻¹' B).indicator (fun _ => (1:ℝ)) | n.comap Z] ω ∂P := by
  let K := (condDistrib Y Z P).comap Z hz
  refine ⟨P ⊗ₘ K, inferInstance,?_,?_⟩
  · ext B hB
    rw [Measure.map_apply measurable_snd hB, Measure.map_apply hy hB,
      show Prod.snd ⁻¹' B = (univ : Set Ω) ×ˢ B by ext; simp,
      Measure.compProd_apply_prod MeasurableSet.univ hB]
    simpa only [univ_inter] using!
      (setLIntegral_condDistrib_of_measurableSet (μ:=P) hz hy.aemeasurable hB
        (MeasurableSet.univ (α:=Ω)))
  intro A B hA hB
  have he := condDistrib_ae_eq_condExp (μ:=P) hz hy hB
  rw [← integral_congr_ae (ae_restrict_of_ae he)]
  simp only [measureReal_def]
  rw [Measure.compProd_apply_prod hA hB, integral_toReal
    (((measurable_condDistrib hB).mono hz.comap_le le_rfl).aemeasurable.restrict)
    (ae_of_all _ fun ω => measure_lt_top (condDistrib Y Z P (Z ω)) _)]
  rfl
end Unified.Couple
#print axioms Unified.Couple.on_core
#print axioms Unified.Couple.core_completion
