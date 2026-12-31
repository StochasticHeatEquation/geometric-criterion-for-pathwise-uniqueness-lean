import CoarseExact.PathCadlag
import DotL11StableDispatch
import L38L11Branch

open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
universe u
set_option maxHeartbeats 1800000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel
variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}

/-- coarse-exponential-test-proof (original v8): any ordinary regularized
solution, and any finite T≥0, K,e,R>0, 0<δ≤1. The physical forward process
is càdlàg and has the exact original spatial generator drift. Its
compensated path is a càdlàg local martingale, witnessed by the increasing
original energy cuts, each of which stops the very same path. The
Lebesgue time integral of the drift is absolutely continuous. Both actual
Gaussian and stable moving-test reads are proved, not hypotheses. -/
theorem coarse_exponential_test (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hR : 0 < R) (hd : 0 < δ) (hd' : δ ≤ 1) :
    (∀ ω, Monotone (fun n : ℕ => cut a T n ω)) ∧
    (∀ n, IsStoppingTime F (fun ω => (cut a T n ω : WithTop ℝ≥0))) ∧
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, cut a T n ω = T) ∧
    (∀ n, Martingale (fun (t : ℝ≥0) ω =>
      ordinaryCompensated r γ K e R δ T X a (min t (cut a T n ω)) ω) F P) ∧
    (∀ᵐ ω ∂P, IsCadlag (fun t : ℝ≥0 => Unified.Laplace30.payoff
      (V K e R ((T:ℝ)+δ-min t T)) (X (min t T) ω))) ∧
    (∀ᵐ ω ∂P, IsCadlag (fun t : ℝ≥0 => ordinaryCompensated r γ K e R δ T X a t ω)) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun t => physicalCoarseDrift r γ K e R δ T X a t ω)
      (Ioc (0:ℝ) (T:ℝ))) ∧
    (∀ᵐ ω ∂P, AbsolutelyContinuousOnInterval
      (fun t => ∫ u in (0:ℝ)..t, physicalCoarseDrift r γ K e R δ T X a u ω) 0 (T:ℝ)) ∧
    (∀ t : ℝ≥0, t ≤ T → ∀ ω,
      ordinaryCompensated r γ K e R δ T X a t ω =
      Unified.Laplace30.payoff (V K e R ((T:ℝ)+δ-t)) (X t ω) -
      ∫ u in Ioc 0 (t:ℝ), physicalCoarseDrift r γ K e R δ T X a u ω) := by
  obtain ⟨hmono,hstop,hex,hm,hi,hid⟩ :=
    coarse_exponential_from_branches ok sol hk he hR hd hd'
      (White.branch ok r T) (stable_branch11 ok)
  exact ⟨hmono,hstop,hex,hm,
    ordinary_payoff_cadlag sol hk he hd,
    ordinary_compensated_cadlag ok sol hk he hR hd,
    physical_drift_integrable ok sol hk he hR hd,
    physical_drift_ac ok sol hk he hR hd,hid⟩

/-- The downstream R6 original RawIto obligation is also discharged on
every deterministic horizon and regularization, not just eventually at
1≤T≤2. -/
theorem coarse_raw_ito (ok : RootAux.Admissible α γ)
    (r : Regularization α) (T : ℝ≥0) : RawIto.{u} r γ T :=
  raw_of_parts ok (smooth_input_all T) (White.branch ok r T) (stable_branch11 ok)

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt

#check @DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.coarse_exponential_test
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.coarse_exponential_test
#check @DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.coarse_raw_ito
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.coarse_raw_ito
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.White.branch
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.stable_branch11
