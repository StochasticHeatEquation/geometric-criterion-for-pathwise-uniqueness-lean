import Unified.LinearInputs16.ProjectIntegral
import Unified.LinearInputs16.CanonicalBridge
import Unified.LinearUnique16.Actual

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop SHEUnified.R2
open scoped Unified.Conv

def stableRows (D : Option (ℝ × ℝ)) : Rows (stableHeat D) :=
  match D with
  | none => freeRows
  | some I => stableIntervalRows I

theorem stableRows_dom (D : Option (ℝ × ℝ)) : Unique.KernelDom (stableRows D) := by
  cases D with
  | none => exact Unique.line_dom
  | some I => exact stableIntervalRows_dom I

theorem spatialDomain_meas (D : Option (ℝ × ℝ)) : MeasurableSet (spatialDomain D) := by
  cases D with
  | none => exact MeasurableSet.univ
  | some I => exact (openInterval I).opened.measurableSet

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {b c u v : ScalarField Ω} {L C : ℝ}
    (W : WhiteNoise P F) (Q : Spatial →L[ℝ] Spatial)
    (hi : ∀ x, Q (Q x) = Q x) (hq : ∀ x y, ⟪Q x,y⟫ = ⟪x,Q y⟫)
    (D : Option (ℝ × ℝ))

theorem linear_projected
    (hb : Multiplier F (spatialDomain D) b L) (hc : Multiplier F (spatialDomain D) c C)
    (hu : FieldL2 P F T u) :
    let B := Project.orthogonalIntegral W Q T hi hq
    let v := onD (spatialDomain D) u
    let y := onD (spatialDomain D) (K B (stableRows D) b c v)
    FieldL2 P F T y ∧
    (∀ᵐ ω ∂P, slice y ω =ᵐ[strip T (spatialDomain D)]
      value (stableHeat D) c u (B.vector (drive (stableHeat D) T b u) T) ω) ∧
    ∀ η : ℝ, 0 < η → energy P T η v ≠ ∞ →
      normη P T η y ≤ ENNReal.ofReal (noiseRate 2 L η + 2*C/η) * normη P T η v := by
  intro B v y
  have hw := Project.orthogonalSpec W Q (Project.orthogonal_contraction Q hi hq) T hi hq
  exact linear_on_domain B hw.adapt (stableRows D) (spatialDomain_meas D) hb hc hu

namespace Unique
variable {σ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω}

theorem stopped_projected
    (hb : Multiplier F (spatialDomain D) b L) (hc : Multiplier F (spatialDomain D) c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P (spatialDomain D) σ R R')
    (hu : Group16Stop.Mild P F T (spatialDomain D) (stableHeat D) μ R c u
      ((Project.orthogonalIntegral W Q T hi hq).vector (drive (stableHeat D) T b u) T))
    (hv : Group16Stop.Mild P F T (spatialDomain D) (stableHeat D) μ R' c v
      ((Project.orthogonalIntegral W Q T hi hq).vector (drive (stableHeat D) T b v) T)) :
    let B := Project.orthogonalIntegral W Q T hi hq
    let K := stableRows D
    (∀ᵐ ω ∂P, ∀ᵐ p ∂strip T (spatialDomain D), p.1.toNNReal ≤ σ ω → slice u ω p = slice v ω p) ∧
    ∀ f : ℝ → ℝ, Measurable f → (∃ M : ℝ, ∀ y, ‖f y‖ ≤ M) →
      Allowed P T (spatialDomain D) c u v f →
      (∀ t ≤ T, ∀ᵐ ω ∂P, t ≤ σ ω →
        state B (spatialDomain D) K μ R b c u f t ω = state B (spatialDomain D) K μ R' b c v f t ω) ∧
      ∀ X Y : ℝ≥0 → Ω → ℝ,
        (∀ t ≤ T, X t =ᵐ[P] state B (spatialDomain D) K μ R b c u f t) →
        (∀ t ≤ T, Y t =ᵐ[P] state B (spatialDomain D) K μ R' b c v f t) →
        (∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) →
        (∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) →
        ∀ᵐ ω ∂P, ∀ t ≤ σ ω, X t ω = Y t ω := by
  intro B K
  have hw := Project.orthogonalSpec W Q (Project.orthogonal_contraction Q hi hq) T hi hq
  exact stopped_linear_uniqueness B hw.adapt K (stableRows_dom D) (spatialDomain_meas D)
    hb hc hs hT hR hu hv

end Unique
end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.linear_projected
#print axioms Unified.LinearInputs16.Unique.stopped_projected
