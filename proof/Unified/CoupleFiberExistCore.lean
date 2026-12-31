import Unified.CoupleFiberExistRect

/-! Sample a standard Borel coordinate of the second space conditional
on the common observation. Only the second space uses disintegration. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Unified.Couple.FiberConstruction
universe u v w
variable {Ω : Type u} {Δ : Type v} {β : Type w} {E : Type*}
    [m : MeasurableSpace Ω] [d : MeasurableSpace Δ] [b : MeasurableSpace β]
    [n : MeasurableSpace E] {P : Measure Ω} {Q : Measure Δ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {L : Ω → E} {K : Δ → E} {Z : Δ → β}

theorem mixed [StandardBorelSpace β] [Nonempty β]
    (hz : Measurable Z) (hl : Measurable L) (hk : Measurable K) (he : P.map L = Q.map K) :
    ∃ R : Measure (Ω × β), IsProbabilityMeasure R ∧ R.map Prod.fst = P ∧ R.map Prod.snd = Q.map Z ∧
      ∀ B : Set β, MeasurableSet B → ∃ g : E → ℝ, Measurable g ∧
        (fun z => g (K z)) =ᵐ[Q] Q[oneOn (Z ⁻¹' B) | n.comap K] ∧
        ∀ A : Set Ω, MeasurableSet A → R.real (A ×ˢ B) = ∫ x in A, g (L x) ∂P := by
  let κ := condDistrib Z K Q
  let ρ := κ.comap L hl
  refine ⟨P ⊗ₘ ρ,inferInstance,Measure.fst_compProd P ρ,?_,?_⟩
  · change (P ⊗ₘ ρ).snd = _
    rw [Measure.snd_compProd,← condDistrib_comp_map hk.aemeasurable hz.aemeasurable,← he]
    ext B hB
    rw [Measure.bind_apply hB ρ.measurable.aemeasurable,
      Measure.bind_apply hB κ.measurable.aemeasurable,lintegral_map (κ.measurable_coe hB) hl]
    rfl
  intro B hB
  refine ⟨fun e => (κ e).real B,(κ.measurable_coe hB).ennreal_toReal,
    condDistrib_ae_eq_condExp hk hz hB,?_⟩
  intro A hA
  rw [measureReal_def,Measure.compProd_apply_prod hA hB,← integral_toReal
    ((ρ.measurable_coe hB).aemeasurable.restrict)
    (ae_of_all _ fun x => measure_lt_top (ρ x) B)]
  rfl

end Unified.Couple.FiberConstruction
