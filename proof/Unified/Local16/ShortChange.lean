import Unified.Local16.Weak
import Unified.Local16.Compensator
import Unified.Local16.BiasLift

/-! Jump change of law in the candidate short-spatial-control-proof,
f286a45f, lines 6171ff. The hypotheses give a genuine local solution.
The result does not assert a Poisson law under random compensation. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open Unified.Clock Unified.Gaussian
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}

structure JumpTilt (c : Control a) (D : MarkedPRM a P F) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (l : ℝ) (I Z : ℝ≥0 → Ω → ℝ)
    (Q : ℝ≥0 → Measure Ω) : Prop where
  cutoff : 0 < l
  small : ∀ p, |c.field l u p| ≤ 1/2 ∧ 1/2 ≤ 1 + c.field l u p ∧ 1 + c.field l u p ≤ 3/2
  predictable : MarkedPredictable F (c.field l u)
  rate : ∀ ω t, Integrable (fun p : ℝ × ℝ => c.field l u (ω,t,p)^2) (volume.prod (marks a)) ∧
    (∫ p : ℝ × ℝ, c.field l u (ω,t,p)^2 ∂volume.prod (marks a)) ≤ c.cap l ∧
    (∫ p : ℝ × ℝ, c.field l u (ω,t,p)^2 ∂volume.prod (marks a)) =
      ∫ y, amplitude c.δ c.N c.γ (c.A y) (u t ω y : ℝ)^2 / smallMoment a l
  kernel : Compensated D (fun z => -Real.log (1+c.field l u z)) I
  likelihood : ∀ t ω, Z t ω = Real.exp (-I t ω - ∫ p in before t,
    c.field l u (ω,p) - Real.log (1 + c.field l u (ω,p)) ∂intensity a)
  positive : ∀ t ω, 0 < Z t ω
  martingale : Martingale Z F P
  density : ∀ t, Q t = P.withDensity (fun ω => ENNReal.ofReal (Z t ω))
  probability : ∀ t, IsProbabilityMeasure (Q t)
  equivalent : ∀ t, ∀ p : Ω → Prop, (∀ᵐ ω ∂Q t, p ω) ↔ ∀ᵐ ω ∂P, p ω
  consistent : ∀ s t, s ≤ t → ∀ E : Set Ω, MeasurableSet[F s] E → Q s E = Q t E
  initial : ∀ t, ∀ E : Set Ω, MeasurableSet[F 0] E → Q t E = P E ∧
    (∫ ω in E, Z t ω ∂P) = P.real E ∧ IntegrableOn (fun ω => Z t ω ^ 2) E P ∧
    (∫ ω in E, Z t ω ^ 2 ∂P) ≤ Real.exp ((t : ℝ) * c.cap l) * P.real E
  compensator : ∀ T, ∀ f : ((ℝ≥0 × Ω) × ℝ × ℝ) → ℝ≥0∞,
    Measurable[F.predictable.prod inferInstance] f →
      (∫⁻ ω, ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω ∂Q T) =
        ∫⁻ z, ENNReal.ofReal (1 + c.field l u z) * f (rearrange z)
          ∂(Q T).prod ((intensity a).restrict (before T))
  transfer : ∀ T, ∀ E : Set Ω, MeasurableSet E → 1/2 ≤ (Q T).real E →
    1 / (4 * Real.exp ((T : ℝ) * c.cap l)) ≤ P.real E
  weak : ∀ T, ∀ f : ℝ → ℝ, IsTest f → Integrable f (μ : Measure ℝ) ∧
    ∃ J : ℝ≥0 → Ω → ℝ,
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => Q T
        {ω | ∃ t ≤ T, ε < |c.newPrimitive l u f (D.N ω) ω n t - J t ω|}) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂Q T, ∀ t ≤ T,
        Integrable f (X t ω : Measure ℝ) ∧
        Integrable (deriv (deriv f)) (X t ω : Measure ℝ) ∧
        IntegrableOn (drift X f ω) (Ioc 0 (t : ℝ)) volume ∧
        pair (X t ω) f = pair μ f +
          (1/2 : ℝ) * (∫ s in Ioc (0 : ℝ) (t : ℝ), drift X f ω s) + J t ω +
          ∫ s in Ioc 0 t, ∫ y, c.spatial u f ω s y ∂volume ∂timeMeasure

theorem short_change [F.IsComplete P] (c : Control a)
    (h : LocalSolution D c.γ μ X u) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∃ I Z Q, JumpTilt c D μ X u l I Z Q := by
  have hu := h.paths.predictable
  filter_upwards [c.small_cutoffs u] with l hl
  have hb := fun p => (hl.2 p).1
  let Q := c.law D hl.1 hu hb
  refine ⟨c.logIntegral D hl.1 hu hb,c.likelihood D hl.1 hu hb,Q,hl.1,hl.2,
    c.predictable l hu,?_,c.logIntegral_spec D hl.1 hu hb,c.likelihood_eq D hl.1 hu hb,
    c.likelihood_pos D hl.1 hu hb,c.likelihood_martingale D hl.1 hu hb,
    fun _ => rfl,c.law_probability D hl.1 hu hb,fun t _ => c.law_ae D hl.1 hu hb t,
    fun _ _ hst _ => c.law_consistent D hl.1 hu hb hst,?_,?_,
    fun t _ => c.transfer_half D hl.1 hu hb t,fun t _ => c.weak_tilt D hl.1 hu hb h t⟩
  · intro ω t
    have hs := c.section_rate hl.1 hu ω t
    exact ⟨hs.1,hs.2,square_rate_eq a hl.1 c.δ c.N c.γ c.A (fun y => (u t ω y : ℝ)) hs.1⟩
  · intro t E hE
    exact ⟨c.law_initial D hl.1 hu hb t hE,c.likelihood_initial D hl.1 hu hb t hE,
      c.likelihood_second_initial D hl.1 hu hb t hE⟩
  · intro t f hf
    have hac : Q t ≪ P := withDensity_absolutelyContinuous _ _
    have hp : MarkedPredictable F (fun z => 1 + c.field l u z) :=
      measurable_const.add (c.predictable l hu)
    exact (bias_lift D hac hp t (fun _ => c.tilted_compensator D hl.1 hu hb t) hf).2

end Unified.Local16.Control
