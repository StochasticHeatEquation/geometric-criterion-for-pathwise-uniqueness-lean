import Unified.CoupleCut

/-! Projecting a joint past event onto the entire first sample. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω Δ : Type*} {H N U : MeasurableSpace Ω} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {X Y : Δ → Ω}

structure Joining (P : Measure Ω) (N : MeasurableSpace Ω) (Q : Measure Δ) (X Y : Δ → Ω) : Prop where
  le : N ≤ m
  left : @MeasurePreserving Δ Ω d m X Q P
  right : @MeasurePreserving Δ Ω d m Y Q P
  rect : ∀ A B, MeasurableSet[m] A → MeasurableSet[m] B →
    Q.real (X ⁻¹' A ∩ Y ⁻¹' B) = ∫ ω in A, P[oneOn B | N] ω ∂P

def Visible (Q : Measure Δ) (X : Δ → Ω) (H : MeasurableSpace Ω) (S : Set Δ) : Prop :=
  ∃ g : Ω → ℝ, Measurable[H] g ∧ Q[oneOn S | m.comap X] =ᵐ[Q] g ∘ X

omit [IsProbabilityMeasure P] in
theorem Joining.project (j : Joining P N Q X Y) {B : Set Ω} (hb : MeasurableSet B) :
    Q[oneOn (Y ⁻¹' B) | m.comap X] =ᵐ[Q] P[oneOn B | N] ∘ X := by
  have hm : Measurable (P[oneOn B | N]) := stronglyMeasurable_condExp.measurable.mono j.le le_rfl
  have hx : @Measurable Δ Ω (m.comap X) m X := measurable_iff_comap_le.mpr le_rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq j.left.measurable.comap_le
    (int_oneOn (j.right.measurable hb))
    (fun _ _ _ => ((j.left.integrable_comp hm.aestronglyMeasurable).mpr
      integrable_condExp).integrableOn) ?_ (hm.comp hx).aestronglyMeasurable).symm
  rintro _ ⟨A,ha,rfl⟩ _
  rw [set_oneOn (j.right.measurable hb),j.rect A B ha hb]
  exact (setIntegral_map (μ:=Q) (g:=X) ha hm.aestronglyMeasurable
    j.left.measurable.aemeasurable).symm.trans (by rw [j.left.map_eq])

theorem Joining.visible_rect (j : Joining P N Q X Y)
    (hh : H ≤ m) (hu : U ≤ m) (hi : Indep H U P) (hc : N ≤ (H ⊓ N) ⊔ U)
    {A B : Set Ω} (ha : MeasurableSet[H] A) (hb : MeasurableSet[H] B) :
    Visible Q X H (X ⁻¹' A ∩ Y ⁻¹' B) := by
  let g := P[oneOn B | H ⊓ N]
  have hgm : Measurable[H] g := stronglyMeasurable_condExp.measurable.mono inf_le_left le_rfl
  have he := past_condExp hh hu j.le hi hc (int_oneOn (hh B hb))
    (show Measurable[H] (oneOn B) from measurable_const.indicator hb)
  have hxp : MeasurableSet[m.comap X] (X ⁻¹' A) := ⟨A,hh _ ha,rfl⟩
  have hs : oneOn (X ⁻¹' A ∩ Y ⁻¹' B) = (X ⁻¹' A).indicator (oneOn (Y ⁻¹' B)) := by
    ext z
    simp only [oneOn, Set.indicator]
    split_ifs <;> grind
  refine ⟨A.indicator g,hgm.indicator ha,?_⟩
  rw [hs]
  refine (condExp_indicator (int_oneOn (j.right.measurable (hh _ hb))) hxp).trans ?_
  filter_upwards [j.project (hh _ hb),j.left.quasiMeasurePreserving.ae he] with z h₁ h₂
  simp only [Function.comp_apply] at *
  by_cases hz : X z ∈ A
  · rw [indicator_of_mem (show z ∈ X ⁻¹' A from hz),indicator_of_mem hz,h₁,h₂]
  rw [indicator_of_notMem (show z ∉ X ⁻¹' A from hz),indicator_of_notMem hz]

end Unified.Couple
