import DS5GateKernel09

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16
open Unified.Local16.Strong (Fixed State)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group11 SHEUnified.Group11.Source
open DotCM.Mix (raw4 restored_raw restore restore_mass sourceDiagnostics
  first_moment real_reading read_source outputBound supportedBox from_moments)
open scoped NNReal ENNReal ProbabilityTheory Unified.Conv
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
set_option maxHeartbeats 2000000
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Filtration ℝ≥0 m} {Q H a K A h α γ q c C : ℝ}
    {p : Trial P F Q H a K A h} {Δ : Ω → State}
    {S : Kernel Ω Z} {Y : Paths.Process Ω} {L : ℝ≥0∞} {R : Ω → ℝ}
open Unified.Mild Unified.Gaussian Unified.Conv Unified.Stable
open scoped BoundedContinuousFunction

variable [G.IsComplete P] [G.IsRightContinuous]
    {v : Paths.Field Ω} {b₀ : ℝ≥0 → Ω → ℝ → ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}


/-- The real response equations. Source finiteness and moments are proved
    separately for each physical edit, without an assumption on the solution. -/
structure Response (P : Measure Ω) (F : Filtration ℝ≥0 m) (a γ : ℝ)
    (S : Kernel Ω Z) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (H : ℝ≥0 → Ω → ℝ → ℝ) (J : ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → Conv.Space) : Prop where
  adapted : Adapted F X
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  pred : Paths.PredictableField F.predictable u
  left : ∀ᵐ p ∂P.prod (volume.restrict (Ioc (0:ℝ) 1)),
    FiniteMeasure.toMeasure (Function.leftLim (fun t => X t p.1) p.2.toNNReal) =
      Paths.densityMeasure (u p.2.toNNReal p.1)
  amplitude : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1),
    ∀ᵐ y ∂volume, |H s.toNNReal ω y| ≤ (u s.toNNReal ω y : ℝ)^γ
  coeff : Tail.Pred F H
  clock : ∀ᵐ ω ∂P, Tail.clock a 0 1 H ω ≠ ∞
  mass : ∀ t ≤ (1:ℝ≥0), ∀ᵐ ω ∂P,
    ((X t ω).mass : ℝ) = J t ω + (S ω).real (Prod.fst ⁻¹' Ioc 0 t)
  mild : ∀ᵐ ω ∂P, ∀ᵐ z ∂Local17.Short.strip 0 1,
    (u z.1.toNNReal ω z.2 : ℝ) = (M 1 ω + Moment.input S 1 ω : Conv.Space) z

theorem Response.data (e : Response P G α γ S Y v b₀ J M)
    (hf : ∀ᵐ ω ∂P, IsFiniteMeasure (S ω))
    (hm : (∫⁻ ω, S ω univ ^ q ∂P) < ∞) :
    Moment.Data P G α γ q 1 S Y v b₀ J M :=
  ⟨e.adapted,e.cadlag,e.zero,e.pred,
    by simpa only [NNReal.coe_one] using e.left,
    by simpa only [NNReal.coe_one] using e.amplitude,
    e.coeff,e.clock,hf,hm,e.mass,by simpa only [NNReal.coe_one] using e.mild⟩

#print axioms Response.data
end DS5.Gate09
