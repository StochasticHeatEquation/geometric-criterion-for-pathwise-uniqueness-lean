import Unified.ResolveConditionWhite

/-! Conditioning at time zero preserves the full random-start equations on
the event subtype, including the chosen conditional noise observations. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable Unified.Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α γ : ℝ} {ξ : Ω → FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {B : Set Ω}

theorem RandomPaths.condition (h : RandomPaths P F α ξ X u)
    (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    RandomPaths (conditioned hB hp) (conditionedFiltration hB) α
      (fun ω => ξ ω.val) (fun t ω => X t ω.val) (fun t ω => u t ω.val) := by
  refine ⟨fun t => (h.adapted t).comp (conditioned_subtype hB t),
    conditioned_ae hB hp h.initial,conditioned_ae hB hp h.cadlag,
    fun e => conditioned_ae hB hp (h.gaussian e),
    Measurable.comp h.predictable (Condition.pred_prod hB),?_⟩
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hdom : (P[|B]).prod ν ≤ (P B)⁻¹ • P.prod ν := by
    rw [← Measure.prod_smul_left]
    exact Measure.prod_mono (cond_dom P B) le_rfl
  have hm := (conditioned_preserving hB hp).prod (MeasurePreserving.id ν)
  exact hm.quasiMeasurePreserving.ae ((Measure.absolutelyContinuous_of_le_smul hdom).ae_le
    h.leftDensity)

omit [IsProbabilityMeasure P] in
theorem Fixed.condition (h : Fixed X P) (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    Fixed (fun t ω => X t ω.val) (conditioned hB hp) := by
  intro t ht
  obtain ⟨v,hm,hv⟩ := h t ht
  exact ⟨fun ω => v ω.val,fun x => (hm x).comp measurable_subtypeVal,conditioned_ae hB hp hv⟩

omit [IsProbabilityMeasure P] in
theorem Dynamics.condition {f : ℝ → ℝ} {I : ℝ≥0 → Ω → ℝ} {J : ℝ≥0 → B → ℝ}
    (h : Dynamics P ξ X f I) (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0)
    (he : ∀ᵐ ω ∂conditioned hB hp, ∀ t, I t ω.val = J t ω) :
    Dynamics (conditioned hB hp) (fun ω => ξ ω.val) (fun t ω => X t ω.val) f J := by
  filter_upwards [conditioned_ae hB hp h,he] with ω hw hj
  refine ⟨hw.1,fun t => ?_⟩
  rw [← hj t]
  exact hw.2 t

variable [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {a : Index} {D : MarkedPRM a P F}

theorem condition_compensated {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated D g I) (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    Compensated (conditionPRM D hB hp) (fun p => g (p.1.val,p.2))
      (fun t ω => I t ω.val) := by
  have hm : MarkedPredictable (conditionedFiltration hB) (fun p => g (p.1.val,p.2)) :=
    by
      have hpred := Measurable.comp hi.predictable (Condition.pred_prod (E := ℝ × ℝ) hB)
      exact hpred
  have hc : LocalCost a (conditioned hB hp) (fun p => g (p.1.val,p.2)) :=
    fun T => conditioned_ae hB hp (hi.localCost T)
  apply Stable.IsIntegral.compensated _ hm hc
  intro T ε hε
  have hu := ENNReal.Tendsto.const_mul (hi.isIntegral T ε hε)
    (Or.inr (ENNReal.inv_ne_top.mpr hp))
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => bot_le) ?_
  intro n
  let S := {ω | ∃ t ≤ T, ε < |primitive a (D.N ω) (fun p => g (ω,p)) n t - I t ω|}
  exact ((conditioned_preserving hB hp).measure_preimage_le S).trans (cond_dom P B S)

private theorem white_on_event (W : WhiteNoise P F) (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0)
    {H : ℝ≥0 → Ω → ℝ → ℝ} {K : ℝ≥0 → B → ℝ → ℝ} {f : ℝ → ℝ}
    (h : PredictableField F H) (hl : LocallySquareIntegrable P H)
    (hD : Dynamics P ξ X f (fun t ω => Real.sqrt 2 * localIntegral W h hl t ω))
    (k : PredictableField (conditionedFiltration hB) K)
    (he : K = fun t ω => H t ω.val) :
    ∃ kl : LocallySquareIntegrable (conditioned hB hp) K,
      Dynamics (conditioned hB hp) (fun ω => ξ ω.val) (fun t ω => X t ω.val) f
        (fun t ω => Real.sqrt 2 * localIntegral (conditionWhite W hB hp) k kl t ω) := by
  subst K
  refine ⟨Condition.white_local hB hp hl,hD.condition hB hp ?_⟩
  filter_upwards [Condition.compare_local W hB hp h hl] with ω hw t
  exact congrArg (Real.sqrt 2 * ·) (hw t)

theorem WhiteStart.condition (h : WhiteStart W γ ξ X u)
    (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    WhiteStart (conditionWhite W hB hp) γ (fun ω => ξ ω.val)
      (fun t ω => X t ω.val) (fun t ω => u t ω.val) := by
  refine ⟨⟨h.1.admissible,h.1.paths.condition hB hp,?_⟩,h.2.condition hB hp⟩
  intro f hf
  obtain ⟨hl,he⟩ := h.1.equation f hf
  have hg := predictable_integrand h.1.paths.predictable γ
    (hf.1.continuous.measurable.comp measurable_snd)
  exact white_on_event W hB hp hg hl he (predictable_integrand (h.1.paths.condition hB hp).predictable γ
    (hf.1.continuous.measurable.comp measurable_snd)) rfl

theorem JumpStart.condition (h : JumpStart D γ ξ X u)
    (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    JumpStart (conditionPRM D hB hp) γ (fun ω => ξ ω.val)
      (fun t ω => X t ω.val) (fun t ω => u t ω.val) := by
  refine ⟨⟨h.1.admissible,h.1.paths.condition hB hp,?_⟩,h.2.condition hB hp⟩
  intro f hf
  obtain ⟨I,hi,he⟩ := h.1.equation f hf
  exact ⟨fun t ω => I t ω.val,condition_compensated hi hB hp,
    he.condition hB hp (.of_forall fun _ _ => rfl)⟩

end Unified.Shift
#print axioms Unified.Shift.WhiteStart.condition
#print axioms Unified.Shift.JumpStart.condition
#print axioms Unified.Shift.conditioned_map
