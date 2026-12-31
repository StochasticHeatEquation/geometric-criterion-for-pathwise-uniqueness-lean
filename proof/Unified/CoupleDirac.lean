import Unified.CoupleAgreement
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! If an observable agrees on a relative self-joining, it factors through
the conditioning variable up to a null set, including when the conditioning
σ-algebra has been augmented by null events. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω Δ D S : Type*} {N H : MeasurableSpace Ω}
    [m : MeasurableSpace Ω] [MeasurableSpace Δ]
    [n : MeasurableSpace D] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {X Y : Δ → Ω} {Z : Ω → D} {T : Ω → S}

lemma same_projection (hn : N ≤ m) (hle : H ≤ N)
    (hc : ∀ A : Set Ω, MeasurableSet[N] A → ∃ B : Set Ω, MeasurableSet[H] B ∧ A =ᵐ[P] B)
    {f : Ω → ℝ} (hi : Integrable f P) : P[f|H] =ᵐ[P] P[f|N] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hn hi
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    (stronglyMeasurable_condExp.mono hle).aestronglyMeasurable
  intro A hA _
  obtain ⟨B,hB,he⟩ := hc A hA
  rw [setIntegral_congr_set he,setIntegral_congr_set (f:=f) he,
    setIntegral_condExp (hle.trans hn) hi hB]

theorem Joining.factor (j : Joining P N Q X Y)
    (hle : n.comap Z ≤ N)
    (hc : ∀ A : Set Ω, MeasurableSet[N] A →
      ∃ B : Set Ω, MeasurableSet[n.comap Z] B ∧ A =ᵐ[P] B)
    (ht : Measurable T) (he : T ∘ X =ᵐ[Q] T ∘ Y) :
    ∃ g : D → S, Measurable g ∧ T =ᵐ[P] g ∘ Z := by
  let e := Real.arctan ∘ embeddingReal S
  have em : MeasurableEmbedding e :=
    (Real.continuous_arctan.measurable.measurableEmbedding Real.arctan_injective).comp
      (measurableEmbedding_embeddingReal S)
  let f := e ∘ T
  have hf : MemLp f 2 P := atan_L2 ((measurable_embeddingReal S).comp ht)
  have he' : f ∘ X =ᵐ[Q] f ∘ Y := he.mono fun _ h => congrArg e h
  have hproj := ((j.agree_iff (em.measurable.comp ht) hf).mp he').trans
    (same_projection j.le hle hc (hf.integrable one_le_two)).symm
  have hmeas : Measurable[n.comap Z] (P[f|n.comap Z]) := stronglyMeasurable_condExp.measurable
  obtain ⟨k,hk,hke⟩ := hmeas.exists_eq_measurable_comp
  let b : ℝ → S := Function.extend e id (fun _ => Classical.arbitrary S)
  have hb : Measurable b := em.measurable_extend measurable_id measurable_const
  refine ⟨b ∘ k,hb.comp hk,?_⟩
  rw [hke] at hproj
  filter_upwards [hproj] with ω hw
  change T ω = b ((k ∘ Z) ω)
  rw [← hw]
  exact (em.injective.extend_apply id (fun _ => Classical.arbitrary S) (T ω)).symm

theorem Joining.dirac (j : Joining P N Q X Y)
    (hle : n.comap Z ≤ N)
    (hc : ∀ A : Set Ω, MeasurableSet[N] A →
      ∃ B : Set Ω, MeasurableSet[n.comap Z] B ∧ A =ᵐ[P] B)
    (hz : Measurable Z) (ht : Measurable T) (he : T ∘ X =ᵐ[Q] T ∘ Y) :
    ∀ᵐ ω ∂P, condDistrib T Z P (Z ω) = Measure.dirac (T ω) := by
  obtain ⟨g,hg,hg'⟩ := j.factor hle hc ht he
  rw [condDistrib_congr_left hg']
  filter_upwards [hg',ae_of_ae_map hz.aemeasurable (condDistrib_comp_self hz.aemeasurable hg)]
    with ω hw hω
  rw [hω,Kernel.deterministic_apply,hw]
  rfl

theorem Joining.factor_comap (j : Joining P (n.comap Z) Q X Y)
    (ht : Measurable T) (he : T ∘ X =ᵐ[Q] T ∘ Y) :
    ∃ g : D → S, Measurable g ∧ T =ᵐ[P] g ∘ Z :=
  j.factor le_rfl (fun A hA => ⟨A,hA,ae_of_all _ fun _ => Iff.rfl⟩) ht he

theorem Joining.dirac_comap (j : Joining P (n.comap Z) Q X Y)
    (hz : Measurable Z) (ht : Measurable T) (he : T ∘ X =ᵐ[Q] T ∘ Y) :
    ∀ᵐ ω ∂P, condDistrib T Z P (Z ω) = Measure.dirac (T ω) :=
  j.dirac le_rfl (fun A hA => ⟨A,hA,ae_of_all _ fun _ => Iff.rfl⟩) hz ht he

end Unified.Couple
#print axioms Unified.Couple.Joining.factor_comap
#print axioms Unified.Couple.Joining.dirac_comap
#print axioms Unified.Couple.Joining.factor
#print axioms Unified.Couple.Joining.dirac
