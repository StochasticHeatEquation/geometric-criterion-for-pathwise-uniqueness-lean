import Unified.Local16.StrongRegularInput
import Unified.Theory15.PastRead

/-! B106 at an arbitrary real cut. A state/future factorization alone is
insufficient for an expectation conditional on the whole old filtration.
Condition the shifted physical noise on each event in its initial field.
The canonical law is again the very same law, also for the compensated
rectangle coordinates in the marked case. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified.Local16
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (whiteRecord)
open Group17.StableArray (fullArray)
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.TerminalInterval
universe v

section Events
variable {Ω : Type v} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {E S : Type*} [MeasurableSpace E] [MeasurableSpace S]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {N : Ω → E} {Z : Ω → S}

def After {Ω : Type v} (G : MeasurableSpace Ω) [m : MeasurableSpace Ω] (P : Measure Ω) (N : Ω → E) (ρ : Measure E) : Prop :=
  ∀ A : Set Ω, MeasurableSet[G] A → P A ≠ 0 → (ProbabilityTheory.cond P A).map N = ρ

theorem after_prod (hG : G ≤ m) (mZ : Measurable[G] Z) (mN : Measurable N)
    (law : After G P N ρ) {B : Set Ω} (hB : MeasurableSet[G] B) :
    (P.restrict B).map (fun w => (Z w,N w)) =
      (P.restrict B).map Z ⊗ₘ Kernel.const S ρ := by
  have mz := mZ.mono hG le_rfl
  rw [Measure.compProd_const]
  apply Measure.ext_prod
  intro U V hu hv
  rw [Measure.map_apply (mz.prodMk mN) (hu.prod hv),
    Measure.restrict_apply ((mz.prodMk mN) (hu.prod hv)), Measure.prod_prod,
    Measure.map_apply mz hu, Measure.restrict_apply (mz hu)]
  let A := Z ⁻¹' U ∩ B
  have hA : MeasurableSet[G] A := (mZ hu).inter hB
  have eq : (fun w => (Z w,N w)) ⁻¹' (U ×ˢ V) ∩ B = A ∩ N ⁻¹' V := by
    ext w
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [eq]
  change P (A ∩ N ⁻¹' V) = P A * ρ V
  by_cases hn : P A = 0
  · rw [measure_mono_null inter_subset_left hn, hn, zero_mul]
  have h : (P A)⁻¹ * P (A ∩ N ⁻¹' V) = ρ V := by
    rw [← law A hA hn, Measure.map_apply mN hv, cond_apply (hG _ hA)]
  rw [← h, ← mul_assoc, ENNReal.mul_inv_cancel hn (measure_ne_top P A), one_mul]

theorem after_integral (hG : G ≤ m) (mZ : Measurable[G] Z) (mN : Measurable N)
    (law : After G P N ρ) {g : S × E → ℝ} (mg : Measurable g)
    (hi : Integrable (fun w => g (Z w,N w)) P) :
    P[fun w => g (Z w,N w) | G] =ᵐ[P] fun w => ∫ a, g (Z w,a) ∂ρ :=
  (Theory15.conditional_pair hG mZ mN (Kernel.const S ρ)
    (fun hB => after_prod hG mZ mN law hB) mg hi).2
end Events

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {α γ : ℝ}

structure Readers (d : ClockRoot.Driver P F α) (b : Strong.Fixed α) (γ : ℝ) (s : ℝ≥0)
    {E : Type} [MeasurableSpace E] (ρ : Measure E) (f : Strong.Reader E)
    (R N : Ω → E) : Prop where
  measurable : Measurable f
  base : MeasurePreserving R P ρ
  future : Measurable N
  past : After (F s) P N ρ
  actual : ∀ μ : FiniteMeasure ℝ, ∃ u : Paths.Field Ω,
    SchemePath d b.scheme γ μ (Strong.track (Strong.onInput f μ R)) u
  restart : ∀ {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω},
    SchemePath d b.scheme γ μ X u →
    ∀ᵐ w ∂P, ∀ t, X (s+t) w = (f (X s w,N w)).val t

set_option maxHeartbeats 1600000 in
theorem readers (d : ClockRoot.Driver P F α) (b : Strong.Fixed α)
    (h : RootAux.Admissible α γ) (s : ℝ≥0) :
    ∃ (E : Type) (_ : MeasurableSpace E) (ρ : Measure E) (_ : IsProbabilityMeasure ρ)
      (f : Strong.Reader E) (R N : Ω → E), Readers d b γ s ρ f R N := by
  have hs : Shift.filtration (τ:=fun _ => s) (Strong.at_stop F s) 0 = F s := by
    exact (Shift.const F s 0).trans (by rw [add_zero])
  cases d with
  | white W =>
    obtain ⟨ρ,hρ,K,hK,f,hf,_,run⟩ := Strong.white_regular_input.{v} b.regular h
    let V := Shift.randomWhite W (τ:=fun _ => s) (Strong.at_stop F s)
    refine ⟨_,_,ρ,hρ,f,whiteRecord W,whiteRecord V,
      hf.measurable,(run W).1,(run V).1.measurable,?_,?_,?_⟩
    · intro A hA hp
      rw [← hs] at hA
      rw [← Shift.conditioned_map hA hp (run V).1.measurable]
      exact (run (Shift.conditionWhite V hA hp)).1.map_eq
    · intro μ
      exact ⟨_,((run W).2 μ).1⟩
    · intro μ X u x
      change WhitePath W b.scheme γ μ X u at x
      obtain ⟨_,_,_,old,_⟩ := (run W).2 μ
      filter_upwards [(old x).2 s,Strong.white_record_shift W s] with w hw he t
      rw [show whiteRecord V w = _ from he]
      exact hw t
  | @marked δ D =>
    obtain ⟨ρ,hρ,K,hK,f,hf,_,run⟩ := Strong.marked_regular_input.{v} δ b.regular h
    let J := Shift.randomPRM D (τ:=fun _ => s) (Strong.at_stop F s)
    refine ⟨_,_,ρ,hρ,f,fullArray D .all,fullArray J .all,
      hf.measurable,(run D).1,(run J).1.measurable,?_,?_,?_⟩
    · intro A hA hp
      rw [← hs] at hA
      rw [← Shift.conditioned_map hA hp (run J).1.measurable,
        ← Measure.map_congr (Strong.marked_condition_array J hA hp)]
      exact (run (Shift.conditionPRM J hA hp)).1.map_eq
    · intro μ
      exact ⟨_,((run D).2 μ).1⟩
    · intro μ X u x
      change MarkedPath D b.scheme γ μ X u at x
      obtain ⟨_,_,_,old,_⟩ := (run D).2 μ
      filter_upwards [(old x).2 s,Strong.marked_record_shift D s] with w hw he t
      rw [show fullArray J .all w = _ from he]
      exact hw t

end Unified.TerminalInterval
