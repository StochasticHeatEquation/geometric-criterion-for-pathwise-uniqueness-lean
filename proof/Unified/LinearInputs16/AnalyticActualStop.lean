import Unified.LinearInputs16.KHomogeneity
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16.Unique
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop SHEUnified.R2
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {b c u v : ScalarField Ω} {L C : ℝ}
    {σ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω}
    (D : Option (ℝ × ℝ)) (hD : ValidDomain D)

def StoppedAnalytic (B : Integral P F T) (μ : Start Ω) (R R' : Source Ω)
    (b c u v : ScalarField Ω) (σ : Ω → ℝ≥0) : Prop :=
  (∀ᵐ ω ∂P, ∀ᵐ p ∂strip T (spatialDomain D), p.1.toNNReal ≤ σ ω → slice u ω p = slice v ω p) ∧
    ∀ f : ℝ → ℝ, Measurable f → (∃ M : ℝ, ∀ y, ‖f y‖ ≤ M) →
      Allowed P T (spatialDomain D) c u v f →
      (∀ t ≤ T, ∀ᵐ ω ∂P, t ≤ σ ω → AnalyticState D B μ R b c u f t ω = AnalyticState D B μ R' b c v f t ω) ∧
      ∀ X Y : ℝ≥0 → Ω → ℝ,
        (∀ t ≤ T, X t =ᵐ[P] AnalyticState D B μ R b c u f t) →
        (∀ t ≤ T, Y t =ᵐ[P] AnalyticState D B μ R' b c v f t) →
        (∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) →
        (∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) →
        ∀ᵐ ω ∂P, ∀ t ≤ σ ω, X t ω = Y t ω

include hD

theorem stopped_white_analytic (W : WhiteNoise P F)
    (hb : Multiplier F (spatialDomain D) b L) (hc : Multiplier F (spatialDomain D) c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P (spatialDomain D) σ R R')
    (hu : Group16Stop.Mild P F T (spatialDomain D) (stableHeat D) μ R c u (Group16Stop.white W (stableHeat D) T b u))
    (hv : Group16Stop.Mild P F T (spatialDomain D) (stableHeat D) μ R' c v (Group16Stop.white W (stableHeat D) T b v)) :
    StoppedAnalytic D (WalshLine.integral W T) μ R R' b c u v σ := by
  have hw := WalshLine.spec W T
  have gu := hu.1.drive_input (stableHeat D) hb
  have gv := hv.1.drive_input (stableHeat D) hb
  have eu : (WalshLine.integral W T).vector (drive (stableHeat D) T b u) T =ᵐ[P] Group16Stop.white W (stableHeat D) T b u :=
    hw.identify gu (Tail.walshMap_spec Conv.basis W gu.pred gu.clock_two)
  have ev : (WalshLine.integral W T).vector (drive (stableHeat D) T b v) T =ᵐ[P] Group16Stop.white W (stableHeat D) T b v :=
    hw.identify gv (Tail.walshMap_spec Conv.basis W gv.pred gv.clock_two)
  exact stopped_linear_analytic D hD (WalshLine.integral W T) hw.adapt hb hc hs hT hR
    (change_terminal hu eu) (change_terminal hv ev)

theorem stopped_projected_analytic (W : WhiteNoise P F) (Q : Spatial →L[ℝ] Spatial)
    (hi : ∀ x, Q (Q x) = Q x) (hq : ∀ x y, ⟪Q x,y⟫ = ⟪x,Q y⟫)
    (hb : Multiplier F (spatialDomain D) b L) (hc : Multiplier F (spatialDomain D) c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P (spatialDomain D) σ R R')
    (hu : Group16Stop.Mild P F T (spatialDomain D) (stableHeat D) μ R c u
      ((Project.orthogonalIntegral W Q T hi hq).vector (drive (stableHeat D) T b u) T))
    (hv : Group16Stop.Mild P F T (spatialDomain D) (stableHeat D) μ R' c v
      ((Project.orthogonalIntegral W Q T hi hq).vector (drive (stableHeat D) T b v) T)) :
    StoppedAnalytic D (Project.orthogonalIntegral W Q T hi hq) μ R R' b c u v σ :=
  stopped_linear_analytic D hD (Project.orthogonalIntegral W Q T hi hq)
    (Project.orthogonalSpec W Q (Project.orthogonal_contraction Q hi hq) T hi hq).adapt hb hc hs hT hR hu hv

theorem stopped_marked_analytic {a : Stable.Index} (N : Stable.MarkedPRM a P F)
    {S : Set Stable.Point} {V : Set ℝ} {ι κ : Type*} [Countable ι] [Countable κ]
    {d : HilbertBasis ι ℝ Space} {e : HilbertBasis κ ℝ Space} {J J' : ℝ≥0 → Ω → Space}
    (hS : MeasurableSet S) (hvV : MeasurableSet V)
    (hv2 : MarkScalarActual.variance a V ≠ ∞)
    (hSV : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V)
    (hb : Multiplier F (spatialDomain D) b L) (hc : Multiplier F (spatialDomain D) c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P (spatialDomain D) σ R R')
    (hu : Group16Stop.Mild P F T (spatialDomain D) (stableHeat D) μ R c u (J T))
    (hv : Group16Stop.Mild P F T (spatialDomain D) (stableHeat D) μ R' c v (J' T))
    (hj : Tail.Jump d N (drive (stableHeat D) T b u) 0 T S J)
    (hj' : Tail.Jump e N (drive (stableHeat D) T b v) 0 T S J') :
    StoppedAnalytic D (MarkScalarActual.integral N hS hvV hv2 hSV T) μ R R' b c u v σ := by
  have hN := MarkScalarActual.spec N hS hvV hv2 hSV T
  have eu := hN.identify (hu.1.drive_input (stableHeat D) hb) hj
  have ev := hN.identify (hv.1.drive_input (stableHeat D) hb) hj'
  exact stopped_linear_analytic D hD (MarkScalarActual.integral N hS hvV hv2 hSV T)
    hN.adapt hb hc hs hT hR (change_terminal hu eu) (change_terminal hv ev)

end Unified.LinearInputs16.Unique
#print axioms Unified.LinearInputs16.Unique.stopped_white_analytic
#print axioms Unified.LinearInputs16.Unique.stopped_projected_analytic
#print axioms Unified.LinearInputs16.Unique.stopped_marked_analytic
