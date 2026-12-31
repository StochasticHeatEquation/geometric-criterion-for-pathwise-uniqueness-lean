import Unified.Local16.VectorProject

/-! Stopping on (0,τ] keeps every causal projection through τ.
One null set suffices for all earlier output times and projections. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω → ℝ≥0 → ℝ → E}
open Unified.BridgeScale Unified.Tail

def stoppedInput (τ : Ω → WithTop ℝ≥0) (H : Ω → ℝ≥0 → ℝ → E) (ω : Ω) (s : ℝ≥0) (y : ℝ) :=
  if 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω then H ω s y else 0

omit m [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem stopped_eq {τ : Ω → WithTop ℝ≥0} {s : ℝ≥0} {ω : Ω} (y : ℝ)
    (hs : 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω) :
    stoppedInput τ H ω s y = H ω s y := ite_eq_left hs

omit m [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem stopped_zero {τ : Ω → WithTop ℝ≥0} {s : ℝ≥0} {ω : Ω} (y : ℝ)
    (hs : ¬ (0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω)) :
    stoppedInput τ H ω s y = 0 := ite_eq_right hs

omit m [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem stopped_clock {τ : Ω → WithTop ℝ≥0} (a : Index) (H : Ω → ℝ≥0 → ℝ → E)
    (T : ℝ≥0) (ω : Ω) : noiseClock a (stoppedInput τ H) T ω ≤ noiseClock a H T ω := by
  refine lintegral_mono fun s => lintegral_mono fun y => ?_
  by_cases hs : 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω
  · simp only [stopped_eq y hs,le_refl]
  · simp [stopped_zero y hs,ENNReal.zero_rpow_of_pos (zero_lt_one.trans a.property.1)]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem stopped_pred {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (h : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.2 p.1.1 p.2)) :
    Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => stoppedInput τ H p.1.2 p.1.1 p.2) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.ite (measurable_fst (β := ℝ) (SheTheorem.predictable_stochasticInterval hτ))
    h measurable_const

theorem causal {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (h : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.2 p.1.1 p.2)) (T : ℝ≥0)
    (hi : ∀ᵐ ω ∂c.law D hl hu hb T, noiseClock a H T ω < ∞)
    {L : ℝ≥0 → Ω → E}
    (hL : Vector.Converges (c.law D hl hu hb T) T (c.primitives D l u (marked H)) L) :
    let Q := c.law D hl hu hb T
    let K := stoppedInput τ H
    let A := noiseClock a K T
    let B := 15 * max 1 (C a)
    ∃ M : ℝ≥0 → Ω → E, Adapted F M ∧ (∀ ω, IsCadlag (fun t => M t ω)) ∧
      Vector.Converges Q T (c.primitives D l u (marked K)) M ∧
      (∀ᵐ ω ∂Q, (∀ t ≤ T, (t : WithTop ℝ≥0) ≤ τ ω → L t ω = M t ω) ∧
        ∀ r : ℝ≥0, (r : WithTop ℝ≥0) ≤ τ ω → ∀ R : E →L[ℝ] E,
          (∀ s, r < s → s ≤ T → ∀ y, R (H ω s y) = 0) → ∀ t ≤ T, R (L t ω) = R (M t ω)) ∧
      ∀ q : ℝ, 1 ≤ q → q < a.val →
        (∫⁻ ω, (peak (size M) T ω)^q ∂Q) ≤
          ENNReal.ofReal (stableConst B.toReal a.val q) * ∫⁻ ω, (A ω)^(q/a.val) ∂Q := by
  intro Q K A B
  have hk := stopped_pred hτ h
  have hj : ∀ᵐ ω ∂Q, A ω < ∞ := hi.mono fun ω hw =>
    (stopped_clock (τ := τ) a H T ω).trans_lt hw
  obtain ⟨M,ha,hc,ht,hq⟩ := c.tilted_noise_clock D hl hu hb hk T hj
  have hM : Vector.Converges Q T (c.primitives D l u (marked K)) M := fun _ hr => (ht _ hr).1
  refine ⟨M,ha,hc,hM,?_,hq⟩
  filter_upwards [c.project D hl hu hb (marked_pred h).1 (marked_pred hk).1 hL hM] with ω hw
  have he (p : Point) (hp : 0 < p.1) (hu' : (p.1 : WithTop ℝ≥0) ≤ τ ω) :
      marked H (ω,p) = marked K (ω,p) := by
    simp only [marked,K,stopped_eq p.2.1 (τ := τ) (ω := ω) ⟨hp,hu'⟩]
  constructor
  · intro t ht hτ'
    exact hw t ht (ContinuousLinearMap.id ℝ E)
      (fun p hp hp' => Or.inl (he p hp ((WithTop.coe_le_coe.mpr hp').trans hτ')))
  · intro r hr R hR t ht
    refine hw t ht R fun p hp hp' => ?_
    by_cases hs : (p.1 : WithTop ℝ≥0) ≤ τ ω
    · exact Or.inl (he p hp hs)
    · have hr' : r < p.1 := WithTop.coe_lt_coe.mp (hr.trans_lt (lt_of_not_ge hs))
      right
      have hz := stopped_zero (H := H) (τ := τ) (ω := ω) (s := p.1) p.2.1 (fun h => hs h.2)
      simp [marked,hz,hR p.1 hr' (hp'.trans ht) p.2.1]

end Unified.Local16.Control
