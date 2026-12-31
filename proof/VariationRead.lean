import JordanWindow
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! For a random finite signed measure on ℝ, measurability of all evaluations
already suffices. In particular there is no measurable choice of Hahn sets. -/
noncomputable section
open MeasureTheory MeasurableSpace Set symmDiff
open scoped ENNReal
namespace Unified.Local20.DC30

def family : Set (Set ℝ) := generateSetAlgebra (countableGeneratingSet ℝ)

theorem family_count : family.Countable :=
  countable_generateSetAlgebra (countable_countableGeneratingSet (α := ℝ))

theorem family_dense (μ : Measure ℝ) [IsFiniteMeasure μ] : μ.MeasureDense family := by
  apply Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ
    isSetAlgebra_generateSetAlgebra
  rw [generateFrom_generateSetAlgebra_eq, generateFrom_countableGeneratingSet]

theorem family_meas {A : Set ℝ} (ha : A ∈ family) : MeasurableSet A :=
  (family_dense (0 : Measure ℝ)).measurable _ ha

theorem pos_read_iff (σ : SignedMeasure ℝ) {A : Set ℝ} (hA : MeasurableSet A) (r : ℝ) :
    r < σ.toJordanDecomposition.posPart.real A ↔ ∃ t : ↥family, r < σ (A ∩ (t : Set ℝ)) := by
  let μ := σ.toJordanDecomposition.posPart
  let ν := σ.toJordanDecomposition.negPart
  constructor
  · intro hr
    obtain ⟨s,hs,hn,hp⟩ := σ.toJordanDecomposition.mutuallySingular.symm
    have hm : μ.real sᶜ = 0 := by rw [Measure.real]; change (μ sᶜ).toReal = 0; simp [μ,hp]
    have hz : ν.real s = 0 := by rw [Measure.real]; simp [ν,hn]
    obtain ⟨t,ht,hd⟩ := (family_dense σ.totalVariation).approx s hs (measure_ne_top _ _)
      (μ.real A-r) (sub_pos.mpr hr)
    have he : σ.totalVariation.real (s ∆ t) < μ.real A-r := by
      rw [Measure.real]
      exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hd
        |>.trans_eq (ENNReal.toReal_ofReal (sub_pos.mpr hr).le)
    have he' : μ.real (s ∆ t) + ν.real (s ∆ t) < μ.real A-r := by
      change (μ+ν).real (s ∆ t) < μ.real A-r at he
      rwa [Measure.real, Measure.add_apply, ENNReal.toReal_add
        (measure_ne_top _ _) (measure_ne_top _ _)] at he
    have h₁ : A ⊆ ((A ∩ t) ∪ (s ∆ t)) ∪ sᶜ := by
      intro x hx
      by_cases hs' : x ∈ s
      · by_cases ht' : x ∈ t
        · exact Or.inl (Or.inl ⟨hx,ht'⟩)
        · exact Or.inl (Or.inr (Or.inl ⟨hs',ht'⟩))
      · exact Or.inr hs'
    have h₂ : A ∩ t ⊆ s ∪ (s ∆ t) := by
      intro x hx
      by_cases hs' : x ∈ s
      · exact Or.inl hs'
      · exact Or.inr (Or.inr ⟨hx.2,hs'⟩)
    have hl : μ.real A ≤ (μ.real (A ∩ t) + μ.real (s ∆ t)) + μ.real sᶜ :=
      (measureReal_mono h₁).trans ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl))
    have hu : ν.real (A ∩ t) ≤ ν.real s + ν.real (s ∆ t) :=
      (measureReal_mono h₂).trans (measureReal_union_le _ _)
    refine ⟨⟨t,ht⟩,?_⟩
    rw [σ.apply_eq_posPart_real_sub_negPart_real (hA.inter (family_meas ht))]
    change r < μ.real (A ∩ t) - ν.real (A ∩ t)
    linarith only [hl,hu,he',hm,hz]
  · rintro ⟨t,ht⟩
    rw [σ.apply_eq_posPart_real_sub_negPart_real (hA.inter (family_meas t.property))] at ht
    exact ht.trans_le ((sub_le_self _ measureReal_nonneg).trans
      (measureReal_mono inter_subset_left))

variable {Ω : Type*} [m : MeasurableSpace Ω] {σ : Ω → SignedMeasure ℝ}

theorem positive_read (h : ∀ A : Set ℝ, MeasurableSet A → Measurable (fun ω => σ ω A))
    {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun ω => (σ ω).toJordanDecomposition.posPart A) := by
  let : Countable (↥family) := family_count.to_subtype
  have hm : Measurable (fun ω => (σ ω).toJordanDecomposition.posPart.real A) := by
    apply measurable_of_Ioi
    intro r
    have he : (fun ω => (σ ω).toJordanDecomposition.posPart.real A) ⁻¹' Ioi r =
        ⋃ t : ↥family, (fun ω => σ ω (A ∩ (t : Set ℝ))) ⁻¹' Ioi r := by
      ext ω
      simp only [mem_preimage,mem_Ioi,mem_iUnion]
      exact pos_read_iff (σ ω) hA r
    rw [he]
    exact MeasurableSet.iUnion fun t =>
      h _ (hA.inter (family_meas t.property)) measurableSet_Ioi
  convert hm.ennreal_ofReal using 1
  funext ω
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem variation_read (h : ∀ A : Set ℝ, MeasurableSet A → Measurable (fun ω => σ ω A)) :
    Measurable (fun ω => (σ ω).totalVariation) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hn := positive_read (σ := fun ω => -σ ω) (fun B hB => (h B hB).neg) hA
  simp only [SignedMeasure.toJordanDecomposition_neg,JordanDecomposition.neg_posPart] at hn
  exact (positive_read h hA).add hn

end Unified.Local20.DC30
end
#check Unified.Local20.DC30.family_count
#print axioms Unified.Local20.DC30.family_count
#check Unified.Local20.DC30.family_dense
#print axioms Unified.Local20.DC30.family_dense
#check Unified.Local20.DC30.family_meas
#print axioms Unified.Local20.DC30.family_meas
#check Unified.Local20.DC30.pos_read_iff
#print axioms Unified.Local20.DC30.pos_read_iff
#check Unified.Local20.DC30.positive_read
#print axioms Unified.Local20.DC30.positive_read
#check Unified.Local20.DC30.variation_read
#print axioms Unified.Local20.DC30.variation_read
