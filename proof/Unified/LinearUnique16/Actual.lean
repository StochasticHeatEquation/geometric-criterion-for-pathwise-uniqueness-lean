import Unified.LinearUnique16.Close
import Unified.LinearInputs16.WalshLine
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.Unique
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T t : ℝ≥0} {D : Set ℝ} {b c u v : ScalarField Ω} {L C M : ℝ} {A : Heat}
    {σ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω} {f : ℝ → ℝ}

lemma change_terminal {Z Z' : Ω → Space}
    (hu : Group16Stop.Mild P F T D A μ R c u Z) (he : Z' =ᵐ[P] Z) :
    Group16Stop.Mild P F T D A μ R c u Z' := by
  refine ⟨hu.1,?_⟩
  filter_upwards [hu.2,he] with ω hw hω
  filter_upwards [hw] with p hp
  simpa only [value,hω] using hp

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

/-- No integral object to be supplied in addition to the original white noise. -/
theorem stopped_white (W : WhiteNoise P F)
    (Q : Rows A) (hd : KernelDom Q) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Group16Stop.Mild P F T D A μ R c u (Group16Stop.white W A T b u))
    (hv : Group16Stop.Mild P F T D A μ R' c v (Group16Stop.white W A T b v)) :
    let B := WalshLine.integral W T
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
  have hw := WalshLine.spec W T
  have gu := hu.1.drive_input A hb
  have gv := hv.1.drive_input A hb
  have eu : B.vector (drive A T b u) T =ᵐ[P] Group16Stop.white W A T b u :=
    hw.identify gu (Tail.walshMap_spec Conv.basis W gu.pred gu.clock_two)
  have ev : B.vector (drive A T b v) T =ᵐ[P] Group16Stop.white W A T b v :=
    hw.identify gv (Tail.walshMap_spec Conv.basis W gv.pred gv.clock_two)
  exact stopped_linear_uniqueness B hw.adapt Q hd hD hb hc hs hT hR
    (change_terminal hu eu) (change_terminal hv ev)

/-- The two actual band convolutions may be read in different output bases.
The finite-variance integral is already supplied at the scalar interface. -/
theorem stopped_band {a : Stable.Index} {N : Stable.MarkedPRM a P F} {S : Set Stable.Point}
    {ι κ : Type*} [Countable ι] [Countable κ] {d : HilbertBasis ι ℝ Space}
    {e : HilbertBasis κ ℝ Space} {J J' : ℝ≥0 → Ω → Space}
    (B : Integral P F T) (hN : MarkScalar B N S)
    (Q : Rows A) (hd : KernelDom Q) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Group16Stop.Mild P F T D A μ R c u (J T))
    (hv : Group16Stop.Mild P F T D A μ R' c v (J' T))
    (hj : Tail.Jump d N (drive A T b u) 0 T S J)
    (hj' : Tail.Jump e N (drive A T b v) 0 T S J') :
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
  have eu := hN.identify (hu.1.drive_input A hb) hj
  have ev := hN.identify (hv.1.drive_input A hb) hj'
  exact stopped_linear_uniqueness B hN.adapt Q hd hD hb hc hs hT hR
    (change_terminal hu eu) (change_terminal hv ev)

end Unified.LinearInputs16.Unique
