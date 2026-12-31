import G19TriangleOutput
import JointTransport.Transfer


open ProbabilityTheory MeasureTheory Set Filter Unified Unified.Mild Unified.Stable SheTheorem
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual SHEClosed.Actual.PathSpace
open SHEClosed.Actual.Limit DotIntegrals.Recorded
open scoped NNReal ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace SHEUnified.Group19.Triangle.Slab
open Unified.JointTransport Unified.Local16.Strong Unified.Couple
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (path)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ℕ → Λ → E} {Z : Ω → E} {π : E → Space × Space} {k : ℕ → ℕ}
    {R : E → ArrayR} {idx : Record}
    {un vn : ℕ → Paths.Field Λ} {u v : Paths.Field Ω}
    {r : Range} {g : Test} {a : Stable.Index}
    {γ : ℝ} {δ : FiniteMeasure ℝ}

variable {μ : FiniteMeasure ℝ} {U₀ : Paths.Process Λ} {u₀ : Paths.Field Λ} {y : Ω → Cad}

/-- The lower coordinate uses the joint path/driver marginal, with zero start allowed. -/
theorem lower_white {B : WhiteNoise Q G} {W : WhiteNoise P F}
    (hu : Gaussian.WeakSolution B γ μ U₀ u₀)
    (hy : Adapted F (track y))
    (hl : Q.map (fun z => (path μ U₀ z,whiteSignal B z)) =
      P.map (fun w => (y w,whiteSignal W w))) :
    Gaussian.WeakSolution W γ μ (track y) (leftDensity (track y)) := by
  have hw : WhiteWeak B (powerCoeff γ) μ U₀ u₀ := by
    refine ⟨hu.paths,fun f hf => ?_⟩
    obtain ⟨hi,li,e⟩ := hu.equation f hf
    exact ⟨Gaussian.predictable_integrand hu.paths.predictable γ
      (hf.1.continuous.measurable.comp measurable_snd),li,e.mono fun _ hw => ⟨hi,hw⟩⟩
  have h := transfer_white_weak hw
    (show Measurable (Function.uncurry (powerCoeff γ)) from measurable_snd.pow_const γ) hy hl
  refine ⟨hu.admissible,h.paths,fun f hf => ?_⟩
  obtain ⟨_,l',e⟩ := h.equation f hf
  exact ⟨e.exists.choose_spec.1,l',e.mono fun _ hw' => hw'.2⟩

theorem lower_marked {B : MarkedPRM a Q G} {W : MarkedPRM a P F}
    (hu : LocalWeakSolution B γ μ U₀ u₀)
    (hy : Adapted F (track y))
    (hl : Q.map (fun z => (path μ U₀ z,markSignal B z)) =
      P.map (fun w => (y w,markSignal W w))) :
    LocalWeakSolution W γ μ (track y) (leftDensity (track y)) := by
  have hw : MarkWeak B (powerCoeff γ) μ U₀ u₀ := by
    refine ⟨hu.paths,fun f hf => ?_⟩
    obtain ⟨hi,I,hI,e⟩ := hu.equation f hf
    exact ⟨I,hI,e.mono fun _ hw => ⟨hi,hw⟩⟩
  have h := transfer_mark_weak hw
    (show Measurable (Function.uncurry (powerCoeff γ)) from measurable_snd.pow_const γ) hy hl
  refine ⟨hu.admissible,h.paths,fun f hf => ?_⟩
  obtain ⟨I,hI,e⟩ := h.equation f hf
  exact ⟨e.exists.choose_spec.1,I,hI,e.mono fun _ hw' => hw'.2⟩

variable (obs : Observation Q G P F X Z π k R un vn (leftDensity (track y)) v)

theorem law_white (h : Admissible 2 γ) {B C : WhiteNoise Q G}
    {W D A : WhiteNoise P F} (pair : whitePair W D)
    (hu : Gaussian.WeakSolution C γ μ U₀ u₀)
    (hy : Adapted F (track y))
    (hl : Q.map (fun z => (path μ U₀ z,whiteSignal C z)) =
      P.map (fun w => (y w,whiteSignal W w)))
    (rb : ∀ i, WhiteRecord B idx (R ∘ X i)) (rd : WhiteRecord D idx (R ∘ Z))
    (res : RationalResidual Q δ (fun i => Prod.snd ∘ π ∘ X i)
      (fun i f => rampAt (stageWhite obs h B i) f))
    (rot : WhiteRotation W D A (leftWeight 2 γ (leftDensity (track y)) v)
      (rightWeight 2 γ (leftDensity (track y)) v)) :
    ∃ V : Paths.Process Ω, WhiteOutput W D A γ μ δ (track y) V (leftDensity (track y)) v :=
  white_coupling obs h pair (lower_white hu hy hl) rb rd res rot

include obs in
theorem law_marked (h : Admissible a.val γ) {B C : MarkedPRM a Q G}
    {W D A : MarkedPRM a P F} (pair : markedPair W D)
    (hu : LocalWeakSolution C γ μ U₀ u₀)
    (hy : Adapted F (track y))
    (hl : Q.map (fun z => (path μ U₀ z,markSignal C z)) =
      P.map (fun w => (y w,markSignal W w)))
    (rb : ∀ i, StableRecord B idx (R ∘ X i)) (rd : StableRecord D idx (R ∘ Z))
    {I : ℕ → ℝ≥0 → Test → Λ → ℝ}
    (hi : ∀ i, MarkTests B ((exponent h).stageField (k i) (un i) (vn i)) (I i))
    (res : RationalResidual Q δ (fun i => Prod.snd ∘ π ∘ X i)
      (fun i f => rampAt (I i) f))
    (rot : MarkedRescaling W D A (leftWeight a.val γ (leftDensity (track y)) v)
      (rightWeight a.val γ (leftDensity (track y)) v)) :
    ∃ V : Paths.Process Ω, MarkedOutput W D A γ μ δ (track y) V (leftDensity (track y)) v :=
  marked_coupling obs h pair (lower_marked hu hy hl) rb rd hi res rot

end SHEUnified.Group19.Triangle.Slab
end
