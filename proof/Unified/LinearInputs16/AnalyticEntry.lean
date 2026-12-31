import Unified.LinearInputs16.AnalyticDom
import Unified.LinearInputs16.MarkEntry
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop SHEUnified.R2
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {b c u v : ScalarField Ω} {L C : ℝ}
    (D : Option (ℝ × ℝ)) (hD : ValidDomain D)

omit [F.IsComplete P] [F.IsRightContinuous] in
/-- Original finite-variance martingale integral: no supplied heat kernel,
rows, domination, auxiliary Brownian motion, or additional bound. -/
theorem linear_mild_inputs_analytic (B : Integral P F T) (ha : ScalarAdapted B)
    (hb : Multiplier F (spatialDomain D) b L) (hc : Multiplier F (spatialDomain D) c C)
    (hu : FieldL2 P F T u) :
    let v := onD (spatialDomain D) u
    let y := onD (spatialDomain D) (K B (analyticRows D hD) b c v)
    FieldL2 P F T y ∧
    (∀ᵐ ω ∂P, slice y ω =ᵐ[strip T (spatialDomain D)]
      value (stableHeat D) c u (B.vector (drive (stableHeat D) T b u) T) ω) ∧
    ∀ η : ℝ, 0 < η → energy P T η v ≠ ∞ →
      normη P T η y ≤ ENNReal.ofReal (noiseRate B.a L η + 2*C/η) * normη P T η v :=
  linear_on_domain B ha (analyticRows D hD) (spatialDomain_meas D) hb hc hu

theorem linear_white_analytic (W : WhiteNoise P F)
    (hb : Multiplier F (spatialDomain D) b L) (hc : Multiplier F (spatialDomain D) c C)
    (hu : FieldL2 P F T u) :
    let B := WalshLine.integral W T
    let v := onD (spatialDomain D) u
    let y := onD (spatialDomain D) (K B (analyticRows D hD) b c v)
    FieldL2 P F T y ∧
    (∀ᵐ ω ∂P, slice y ω =ᵐ[strip T (spatialDomain D)]
      value (stableHeat D) c u (B.vector (drive (stableHeat D) T b u) T) ω) ∧
    ∀ η : ℝ, 0 < η → energy P T η v ≠ ∞ →
      normη P T η y ≤ ENNReal.ofReal (noiseRate 2 L η + 2*C/η) * normη P T η v :=
  linear_mild_inputs_analytic D hD (WalshLine.integral W T) (WalshLine.spec W T).adapt hb hc hu

theorem linear_projected_analytic (W : WhiteNoise P F) (Q : Spatial →L[ℝ] Spatial)
    (hi : ∀ x, Q (Q x) = Q x) (hq : ∀ x y, ⟪Q x,y⟫ = ⟪x,Q y⟫)
    (hb : Multiplier F (spatialDomain D) b L) (hc : Multiplier F (spatialDomain D) c C)
    (hu : FieldL2 P F T u) :
    let B := Project.orthogonalIntegral W Q T hi hq
    let v := onD (spatialDomain D) u
    let y := onD (spatialDomain D) (K B (analyticRows D hD) b c v)
    FieldL2 P F T y ∧
    (∀ᵐ ω ∂P, slice y ω =ᵐ[strip T (spatialDomain D)]
      value (stableHeat D) c u (B.vector (drive (stableHeat D) T b u) T) ω) ∧
    ∀ η : ℝ, 0 < η → energy P T η v ≠ ∞ →
      normη P T η y ≤ ENNReal.ofReal (noiseRate 2 L η + 2*C/η) * normη P T η v :=
  linear_mild_inputs_analytic D hD (Project.orthogonalIntegral W Q T hi hq)
    (Project.orthogonalSpec W Q (Project.orthogonal_contraction Q hi hq) T hi hq).adapt hb hc hu

theorem linear_marked_analytic {a : Stable.Index} (N : Stable.MarkedPRM a P F)
    {S : Set Stable.Point} {V : Set ℝ}
    (hS : MeasurableSet S) (hv : MeasurableSet V)
    (hv2 : MarkScalarActual.variance a V ≠ ∞)
    (hSV : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V)
    (hb : Multiplier F (spatialDomain D) b L) (hc : Multiplier F (spatialDomain D) c C)
    (hu : FieldL2 P F T u) :
    let B := MarkScalarActual.integral N hS hv hv2 hSV T
    let v := onD (spatialDomain D) u
    let y := onD (spatialDomain D) (K B (analyticRows D hD) b c v)
    Tail.Jump Conv.basis N (drive (stableHeat D) T b u) 0 T S (B.vector (drive (stableHeat D) T b u)) ∧
    FieldL2 P F T y ∧
    (∀ᵐ ω ∂P, slice y ω =ᵐ[strip T (spatialDomain D)]
      value (stableHeat D) c u (B.vector (drive (stableHeat D) T b u) T) ω) ∧
    ∀ η : ℝ, 0 < η → energy P T η v ≠ ∞ →
      normη P T η y ≤ ENNReal.ofReal (noiseRate (MarkScalarActual.variance a V).toNNReal L η + 2*C/η) *
        normη P T η v :=
  linear_marked_on_domain hS hv hv2 hSV (analyticRows D hD) (spatialDomain_meas D) hb hc hu

namespace Unique
variable {σ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω}

def AnalyticState (B : Integral P F T) (μ : Start Ω) (R : Source Ω)
    (b c u : ScalarField Ω) (f : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∫ y in spatialDomain D, stableTest D t f (0,y) ∂(μ ω).toMeasure) +
  (∫ q in Iic t ×ˢ spatialDomain D, stableTest D t f q ∂(R ω).toMeasure) +
  B.scalar (fun s ω y => stableTest D t f (s,y) * (b s ω y * u s ω y)) t ω +
  ∫ p, slice (fun s ω y => stableTest D t f (s,y) * (c s ω y * u s ω y)) ω p ∂strip t (spatialDomain D)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem analytic_state_eq (B : Integral P F T)
    (hb : Multiplier F (spatialDomain D) b L) (hc : Multiplier F (spatialDomain D) c C)
    (f : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    state B (spatialDomain D) (analyticRows D hD) μ R b c u f t ω =
      AnalyticState D B μ R b c u f t ω := by
  have hM : (∫ y in spatialDomain D, propTest (spatialDomain D) (analyticRows D hD) f t 0 y ∂(μ ω).toMeasure) =
    ∫ y in spatialDomain D, stableTest D t f (0,y) ∂(μ ω).toMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μ ω).toMeasure) (spatialDomain_meas D)] with y hy
    exact analytic_propTest D hD f t 0 hy
  have hR : (∫ q in Iic t ×ˢ spatialDomain D, propTest (spatialDomain D) (analyticRows D hD) f t q.1 q.2 ∂(R ω).toMeasure) =
    ∫ q in Iic t ×ˢ spatialDomain D, stableTest D t f q ∂(R ω).toMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(R ω).toMeasure) (measurableSet_Iic.prod (spatialDomain_meas D))] with q hq
    exact analytic_propTest D hD f t q.1 hq.2
  have hF (d : ScalarField Ω) (M : ℝ) (hd : Multiplier F (spatialDomain D) d M) :
      testField (spatialDomain D) (analyticRows D hD) f t d u =
        fun s ω y => stableTest D t f (s,y) * (d s ω y * u s ω y) := by
    funext s ω y
    by_cases hy : y ∈ spatialDomain D
    · rw [testField,analytic_propTest D hD f t s hy]
    · rw [testField,hd.supp s ω y hy,zero_mul,mul_zero,mul_zero]
  rw [state,AnalyticState,hM,hR,hF b L hb,hF c C hc]

include hD
omit [F.IsComplete P] in
theorem stopped_linear_analytic (B : Integral P F T) (ha : ScalarAdapted B)
    (hb : Multiplier F (spatialDomain D) b L) (hc : Multiplier F (spatialDomain D) c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P (spatialDomain D) σ R R')
    (hu : Group16Stop.Mild P F T (spatialDomain D) (stableHeat D) μ R c u (B.vector (drive (stableHeat D) T b u) T))
    (hv : Group16Stop.Mild P F T (spatialDomain D) (stableHeat D) μ R' c v (B.vector (drive (stableHeat D) T b v) T)) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂strip T (spatialDomain D), p.1.toNNReal ≤ σ ω → slice u ω p = slice v ω p) ∧
    ∀ f : ℝ → ℝ, Measurable f → (∃ M : ℝ, ∀ y, ‖f y‖ ≤ M) →
      Allowed P T (spatialDomain D) c u v f →
      (∀ t ≤ T, ∀ᵐ ω ∂P, t ≤ σ ω → AnalyticState D B μ R b c u f t ω = AnalyticState D B μ R' b c v f t ω) ∧
      ∀ X Y : ℝ≥0 → Ω → ℝ,
        (∀ t ≤ T, X t =ᵐ[P] AnalyticState D B μ R b c u f t) →
        (∀ t ≤ T, Y t =ᵐ[P] AnalyticState D B μ R' b c v f t) →
        (∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) →
        (∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω)) →
        ∀ᵐ ω ∂P, ∀ t ≤ σ ω, X t ω = Y t ω := by
  have h := stopped_linear_uniqueness B ha (analyticRows D hD) (analyticRows_dom D hD)
    (spatialDomain_meas D) hb hc hs hT hR hu hv
  refine ⟨h.1,?_⟩
  intro f hf hm hallowed
  have he := h.2 f hf hm hallowed
  have h1 (t : ℝ≥0) : state B (spatialDomain D) (analyticRows D hD) μ R b c u f t = AnalyticState D B μ R b c u f t :=
    funext (analytic_state_eq D hD B hb hc f t)
  have h2 (t : ℝ≥0) : state B (spatialDomain D) (analyticRows D hD) μ R' b c v f t = AnalyticState D B μ R' b c v f t :=
    funext (analytic_state_eq D hD B hb hc f t)
  simpa only [h1,h2] using he

end Unique
end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.linear_mild_inputs_analytic
#print axioms Unified.LinearInputs16.linear_white_analytic
#print axioms Unified.LinearInputs16.linear_projected_analytic
#print axioms Unified.LinearInputs16.linear_marked_analytic
#print axioms Unified.LinearInputs16.Unique.analytic_state_eq
#print axioms Unified.LinearInputs16.Unique.stopped_linear_analytic
