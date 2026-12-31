import Unified.CoupleFiber
import Unified.CoupleProduct

/-! A rectangle criterion for a joining over a common observation.
The image law of the observation and the second sample identifies the
second marginal and forces the two observed inputs to agree. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Unified.Couple.FiberConstruction
universe u v w
variable {Ω : Type u} {Δ : Type v} {Γ : Type w} {E : Type*}
    [m : MeasurableSpace Ω] [d : MeasurableSpace Δ] [c : MeasurableSpace Γ]
    [n : MeasurableSpace E] {P : Measure Ω} {Q : Measure Δ} {R : Measure Γ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {X : Γ → Ω} {Y : Γ → Δ} {L : Ω → E} {K : Δ → E}

def Rect (P : Measure Ω) (Q : Measure Δ) (R : Measure Γ)
    (L : Ω → E) (K : Δ → E) (X : Γ → Ω) (Y : Γ → Δ) : Prop :=
  ∀ B : Set Δ, MeasurableSet B → ∃ g : E → ℝ, Measurable g ∧
    (fun z => g (K z)) =ᵐ[Q] Q[oneOn B | n.comap K] ∧
    ∀ A : Set Ω, MeasurableSet A →
      R.real (X ⁻¹' A ∩ Y ⁻¹' B) = ∫ x in A, g (L x) ∂P

omit [IsProbabilityMeasure P] in
theorem law (hx : Measurable X) (hy : Measurable Y) (hl : Measurable L) (hk : Measurable K)
    (he : P.map L = Q.map K) (hr : Rect P Q R L K X Y) :
    R.map (fun z => (L (X z),Y z)) = Q.map (fun y => (K y,y)) := by
  apply Measure.ext_prod
  intro S B hS hB
  obtain ⟨g,hg,hgk,hgL⟩ := hr B hB
  erw [Measure.map_apply ((hl.comp hx).prodMk hy) (hS.prod hB),
    Measure.map_apply (hk.prodMk measurable_id) (hS.prod hB)]
  change R (X ⁻¹' (L ⁻¹' S) ∩ Y ⁻¹' B) = Q (K ⁻¹' S ∩ B)
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [hgL _ (hl hS),← setIntegral_map hS hg.aestronglyMeasurable hl.aemeasurable,he,
    setIntegral_map hS hg.aestronglyMeasurable hk.aemeasurable,
    integral_congr_ae (ae_restrict_of_ae hgk),
    setIntegral_condExp hk.comap_le (int_oneOn hB) (show MeasurableSet[n.comap K] (K ⁻¹' S)
      from ⟨S,hS,rfl⟩),set_oneOn hB]

omit [IsProbabilityMeasure P] in
theorem mk [MeasurableEq E] (hx : MeasurePreserving X R P) (hy : Measurable Y)
    (hl : Measurable L) (hk : Measurable K)
    (he : P.map L = Q.map K) (hr : Rect P Q R L K X Y) : Fiber P Q R L K X Y := by
  have hj := law hx.measurable hy hl hk he hr
  have hY : MeasurePreserving Y R Q := by
    refine ⟨hy,?_⟩
    have hh := congrArg Measure.snd hj
    erw [Measure.snd_map_prodMk₀ (hl.comp hx.measurable).aemeasurable hy.aemeasurable,
      Measure.snd_map_prodMk₀ hk.aemeasurable aemeasurable_id,Measure.map_id] at hh
    exact hh
  have ha : L ∘ X =ᵐ[R] K ∘ Y := by
    have hm : Measurable (fun z => (L (X z),Y z)) := (hl.comp hx.measurable).prodMk hy
    refine ae_of_ae_map (p:=fun z : E × Δ => z.1 = K z.2) hm.aemeasurable ?_
    erw [hj,ae_map_iff (hk.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun measurable_fst (hk.comp measurable_snd))]
    exact ae_of_all _ fun _ => rfl
  refine ⟨hx,hY,ha,?_⟩
  intro B hB
  obtain ⟨g,hg,hgk,hgL⟩ := hr B hB
  have h₁ : (g ∘ L) ∘ X =ᵐ[R] Q[oneOn B | n.comap K] ∘ Y := by
    filter_upwards [ha,hY.quasiMeasurePreserving.ae hgk] with z hz h
    exact (congrArg g hz).trans h
  refine EventuallyEq.trans (g:=(g ∘ L) ∘ X) ?_ h₁
  have hm := hg.comp hl
  have hi : Integrable ((g ∘ L) ∘ X) R :=
    ((hY.integrable_comp integrable_condExp.aestronglyMeasurable).mpr
      integrable_condExp).congr h₁.symm
  have hmX : @Measurable Γ Ω (m.comap X) m X := Measurable.of_comap_le le_rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq hx.measurable.comap_le
    (int_oneOn (hy hB)) (fun _ _ _ => hi.integrableOn) ?_
    (hm.comp hmX).aestronglyMeasurable).symm
  rintro _ ⟨A,hA,rfl⟩ _
  rw [set_oneOn (hy hB),hgL A hA]
  exact (setIntegral_map (μ:=R) (g:=X) hA hm.aestronglyMeasurable
    hx.measurable.aemeasurable).symm.trans (by rw [hx.map_eq]; rfl)

end Unified.Couple.FiberConstruction
