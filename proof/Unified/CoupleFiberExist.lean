import Unified.CoupleFiberExistCore

/-! Joining two probability spaces over equal input laws. Only the second
sample requires a standard Borel core. The common observation space needs
a measurable diagonal but need not itself be standard Borel. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Unified.Couple
universe u v
variable {Ω : Type u} {Δ : Type v} {E : Type*}
    [m : MeasurableSpace Ω] [d : MeasurableSpace Δ] [n : MeasurableSpace E] [MeasurableEq E]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {L : Ω → E} {K : Δ → E}

theorem FiberConstruction.from_core {β : Type v} [b : MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] {Z : Δ → β} {g : β → Δ}
    (hz : Measurable Z) (hg : NullMeasurable g (Q.map Z)) (hinv : Function.LeftInverse g Z)
    (hl : Measurable L) (hk : Measurable K) (he : P.map L = Q.map K) :
    ∃ (Γ : Type (max u v)) (_ : MeasurableSpace Γ) (R : Measure Γ),
      IsProbabilityMeasure R ∧ R.IsComplete ∧ ∃ (X : Γ → Ω) (Y : Γ → Δ), Fiber P Q R L K X Y := by
  obtain ⟨R,hR,hfst,hsnd,hr⟩ := FiberConstruction.mixed hz hl hk he
  have hpre {A B : Set β} (heq : A =ᵐ[Q.map Z] B) :
      Prod.snd ⁻¹' A =ᵐ[R] Prod.snd ⁻¹' B := by
    rw [← hsnd] at heq
    exact ae_of_ae_map measurable_snd.aemeasurable heq
  have h2 : NullMeasurable (fun p : Ω × β => g p.2) R := by
    intro B hB
    obtain ⟨C,hC,hBC⟩ := hg hB
    exact ⟨Prod.snd ⁻¹' C,measurable_snd hC,hpre hBC⟩
  let Γ := NullMeasurableSpace (Ω × β) R
  let M : Measure Γ := R.completion
  have hM : IsProbabilityMeasure M := ⟨measure_univ (μ:=R)⟩
  let X : Γ → Ω := fun p => p.1
  let Y : Γ → Δ := fun p => g p.2
  have hx : Measurable X := (measurable_fst.nullMeasurable (μ:=R)).measurable'
  have hX : MeasurePreserving X M P := by
    refine ⟨hx,?_⟩
    ext A hA
    rw [Measure.map_apply hx hA]
    exact (Measure.map_apply (μ:=R) measurable_fst hA).symm.trans (by rw [hfst])
  refine ⟨Γ,inferInstance,M,hM,inferInstance,X,Y,
    FiberConstruction.mk hX h2.measurable' hl hk he ?_⟩
  intro B hB
  obtain ⟨C,hC,hBC⟩ := hg hB
  obtain ⟨φ,hφ,hφK,hφL⟩ := hr C hC
  refine ⟨φ,hφ,hφK.trans (condExp_congr_ae ?_),?_⟩
  · filter_upwards [ae_of_ae_map hz.aemeasurable hBC] with z h
    change (g (Z z) ∈ B) ↔ (Z z ∈ C) at h
    rw [hinv z] at h
    by_cases ho : z ∈ B <;> simp [oneOn,ho,← h]
  intro A hA
  refine Eq.trans ?_ (hφL A hA)
  change R.real (A ×ˢ (g ⁻¹' B)) = R.real (A ×ˢ C)
  apply measureReal_congr
  filter_upwards [hpre hBC] with z h
  exact and_congr_right fun _ => h

theorem fiber_exists (hc : Core Q) (hl : Measurable L) (hk : Measurable K)
    (he : P.map L = Q.map K) :
    ∃ (Γ : Type (max u v)) (_ : MeasurableSpace Γ) (R : Measure Γ),
      IsProbabilityMeasure R ∧ R.IsComplete ∧ ∃ (X : Γ → Ω) (Y : Γ → Δ), Fiber P Q R L K X Y := by
  obtain ⟨d₀,hle,hs,hnull⟩ := hc
  have hg : @NullMeasurable Δ Δ d₀ d id (Q.trim hle) := fun S hS => hnull S hS
  rw [trim_eq_map hle] at hg
  exact @FiberConstruction.from_core Ω Δ E m d n _ P Q _ _ L K Δ d₀ hs
    (nonempty_of_isProbabilityMeasure (m0:=d) Q) id id (measurable_id'' hle) hg
    (fun _ => rfl) hl hk he

end Unified.Couple
