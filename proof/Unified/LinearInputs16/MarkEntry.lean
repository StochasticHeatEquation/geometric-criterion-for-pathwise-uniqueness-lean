import Unified.LinearInputs16.MarkVector
import Unified.LinearInputs16.KilledCanonical
import Unified.LinearUnique16.Actual

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C : ℝ} {A : Heat}
    {a : Stable.Index} {N : Stable.MarkedPRM a P F}
    {S : Set Stable.Point} {V : Set ℝ}

/-- Actual same-N finite-mark linear map, zero extended from the physical
domain. Its Hilbert integral is now constructed rather than assumed. -/
theorem linear_marked_on_domain
    (hS : MeasurableSet S) (hv : MeasurableSet V)
    (hv2 : MarkScalarActual.variance a V ≠ ∞)
    (hSV : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V)
    (R : Rows A) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C) (hu : FieldL2 P F T u) :
    let B := MarkScalarActual.integral N hS hv hv2 hSV T
    let v := onD D u
    let y := onD D (K B R b c v)
    Tail.Jump Conv.basis N (drive A T b u) 0 T S (B.vector (drive A T b u)) ∧
    FieldL2 P F T y ∧
    (∀ᵐ ω ∂P, slice y ω =ᵐ[strip T D] value A c u (B.vector (drive A T b u) T) ω) ∧
    ∀ η : ℝ, 0 < η → energy P T η v ≠ ∞ →
      normη P T η y ≤ ENNReal.ofReal
        (noiseRate (MarkScalarActual.variance a V).toNNReal L η + 2*C/η) * normη P T η v := by
  intro B v y
  have hw := MarkScalarActual.spec N hS hv hv2 hSV T
  exact ⟨MarkScalarActual.vector_spec N hS hv hv2 hSV (hu.drive_input A hb),
    linear_on_domain B hw.adapt R hD hb hc hu⟩

namespace Unique
variable {σ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω}

/-- Concrete stopped linear uniqueness on the same original finite-mark
PRM. No integral object, scalar specification, or α clock is supplied. -/
theorem stopped_marked
    {ι κ : Type*} [Countable ι] [Countable κ] {d : HilbertBasis ι ℝ Space}
    {e : HilbertBasis κ ℝ Space} {J J' : ℝ≥0 → Ω → Space}
    (hS : MeasurableSet S) (hvV : MeasurableSet V)
    (hv2 : MarkScalarActual.variance a V ≠ ∞)
    (hSV : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V)
    (Q : Rows A) (hd : KernelDom Q) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Group16Stop.Mild P F T D A μ R c u (J T))
    (hv : Group16Stop.Mild P F T D A μ R' c v (J' T))
    (hj : Tail.Jump d N (drive A T b u) 0 T S J)
    (hj' : Tail.Jump e N (drive A T b v) 0 T S J') :
    let B := MarkScalarActual.integral N hS hvV hv2 hSV T
    (∀ᵐ ω ∂P, ∀ᵐ p ∂strip T D, p.1.toNNReal ≤ σ ω → slice u ω p = slice v ω p) ∧
    ∀ f : ℝ → ℝ, Measurable f → (∃ M : ℝ, ∀ y, ‖f y‖ ≤ M) → Allowed P T D c u v f →
      (∀ t ≤ T, ∀ᵐ ω ∂P, t ≤ σ ω →
        state B D Q μ R b c u f t ω = state B D Q μ R' b c v f t ω) ∧
      ∀ X Y : ℝ≥0 → Ω → ℝ,
        (∀ t ≤ T, X t =ᵐ[P] state B D Q μ R b c u f t) →
        (∀ t ≤ T, Y t =ᵐ[P] state B D Q μ R' b c v f t) →
        (∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) →
        (∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) →
        ∀ᵐ ω ∂P, ∀ t ≤ σ ω, X t ω = Y t ω := by
  intro B
  exact stopped_band B (MarkScalarActual.spec N hS hvV hv2 hSV T)
    Q hd hD hb hc hs hT hR hu hv hj hj'

end Unique
end Unified.LinearInputs16

#print axioms Unified.LinearInputs16.linear_marked_on_domain
#print axioms Unified.LinearInputs16.Unique.stopped_marked
