import DotBias6.FieldTailCap
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6


variable {Ω E : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {K : ℝ≥0 → Ω → ℝ → E} {r v : ℝ≥0} {α : ℝ} {Q : Measure Ω} {B : ℝ≥0∞}

variable {σ : Ω → ℝ≥0}

theorem stopVector_spec (h : Tail.Pred F K)
    (hs : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) (hv : ∀ ω, σ ω ≤ v)
    (ha : 0 < α) (r : ℝ≥0) :
    let U := stopVector (fun ω => ↑(σ ω)) K
    Tail.Pred F U ∧ (∀ ω t y, σ ω < t → U t ω y = 0) ∧
      ∀ ω, Tail.clock α r v U ω = Tail.clock α r (σ ω) K ω := by
  intro U
  have hp : Tail.Pred F U := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.ite (measurable_fst (β := ℝ)
      (SheTheorem.predictable_stochasticInterval hs)) h measurable_const
  have hz (ω t y) (ht : σ ω < t) : U t ω y = 0 :=
    ite_eq_right (fun he => (WithTop.coe_lt_coe.mpr ht).not_ge he.2)
  refine ⟨hp,hz,fun ω => ?_⟩
  rw [strip_clock hp,strip_clock h,stripMeasure,stripMeasure,
    lintegral_prod _ ?_,lintegral_prod _ ?_,← lintegral_indicator measurableSet_Ioc,
    ← lintegral_indicator measurableSet_Ioc]
  · apply lintegral_congr
    intro t
    by_cases ht : t ∈ Ioc r (σ ω)
    · rw [indicator_of_mem (show t ∈ Ioc r v from ⟨ht.1,ht.2.trans (hv ω)⟩),indicator_of_mem ht]
      have h0 : 0 < t := lt_of_le_of_lt bot_le ht.1
      apply lintegral_congr
      intro y
      have ht0 : 0 < t ∧ (t:WithTop ℝ≥0) ≤ ↑(σ ω) := ⟨h0,WithTop.coe_le_coe.mpr ht.2⟩
      change ‖stopVector _ _ _ _ _‖ₑ ^ α = _
      rw [stopVector,ite_eq_left ht0]
    rw [indicator_of_notMem ht]
    by_cases ht' : t ∈ Ioc r v
    · rw [indicator_of_mem ht']
      have h0 : σ ω < t := lt_of_not_ge (fun he => ht ⟨ht'.1,he⟩)
      simp [hz ω _ _ h0,ENNReal.zero_rpow_of_pos ha]
    rw [indicator_of_notMem ht']
  all_goals
    first
    | exact (((Measurable.mono h (MeasurableSpace.prod_mono
        (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl).comp
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).eNorm.pow_const _).aemeasurable
    | exact (((Measurable.mono hp (MeasurableSpace.prod_mono
        (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl).comp
        ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).eNorm.pow_const _).aemeasurable

theorem capped_stopped_field (h : Tail.Pred F K)
    (hs : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0))) (hv : ∀ ω, σ ω ≤ v)
    (ha : 0 < α) (hB : B ≠ ∞)
    (hb : ∀ᵐ ω ∂Q, Tail.clock α r (σ ω) K ω ≤ B) :
    ∃ H : ℝ≥0 → Ω → ℝ → E, Tail.Pred F H ∧
      (∀ ω t y, σ ω < t → H t ω y = 0) ∧ (∀ ω, Tail.clock α r v H ω ≠ ∞) ∧
      (∀ᵐ ω ∂Q, ∀ s y, H s ω y = stopVector (fun z => ↑(σ z)) K s ω y) ∧
      (∀ᵐ ω ∂Q, Tail.clock α r v H ω ≤ B) := by
  obtain ⟨hp,hz,he⟩ := stopVector_spec h hs hv ha r
  simp_rw [← he] at hb
  obtain ⟨hm,hu,hq⟩ := tailCap_spec hp ha hb
  refine ⟨_,hm,?_,fun ω => ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨hB,by norm_num⟩) (hu ω),hq.mono fun _ hx => hx.1,hq.mono fun _ hx => hx.2⟩
  intro ω t y ht
  unfold tailCap
  split
  · exact hz ω t y ht
  · rfl

def tailFactor (α : ℝ) : ℝ :=
  if h : α ∈ Ioo (1:ℝ) 2 then (biasTailConstant ⟨α,h⟩).toReal else 32

theorem tailFactor_stable (a : Index) : tailFactor a.val = (biasTailConstant a).toReal :=
  dif_pos a.property

theorem tailFactor_white : tailFactor 2 = 32 := by simp [tailFactor]

theorem tailFactor_nonneg (α : ℝ) : 0 ≤ tailFactor α := by
  unfold tailFactor
  split
  · exact ENNReal.toReal_nonneg
  · norm_num

#print axioms stopVector_spec
#print axioms capped_stopped_field
#print axioms tailFactor_stable
end DotBias6
