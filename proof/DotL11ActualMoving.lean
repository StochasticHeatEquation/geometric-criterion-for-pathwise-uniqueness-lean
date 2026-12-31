import DotL11StableDispatch
import CoarseExact.SmoothFamily
import L38L11Branch

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt
open Unified.Gaussian
variable {φ ψ : Mild.Family} {C : ℝ} {t : ℝ≥0} {s : ℝ}
    {f q : ℕ → Shape} {G : Mild.Test → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}

/-- Fixed profiles are those of L04. For each driver the two conclusions
use the very same stopped process, over the original SchemePath. -/
theorem actual_profile_approximation (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hR : 0 < R) (hd : 0 < δ) (T : ℝ≥0) :
    Approximation ok sol hk he hd R T (smoothF K e R) (smoothQ K e R) := by
  obtain ⟨C,h⟩ := regular_profiles_all T hk he hR hd
  cases D with
  | white W => exact White.approximation ok sol hk he hd h
  | @marked i J =>
    exact fun n => ⟨_,stable_same_pair ok sol hk he hd h n⟩

/-- This pointwise time-horizon API is unrestricted in T and in the
positive shift δ. In particular it does not pass through regularLimit. -/
theorem actual_moving_all (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hR : 0 < R) (hd : 0 < δ) (T : ℝ≥0) :
    ∀ n, MovingTest P K e R δ T μ X a n (actualNoise ok sol hk he hd R T n) := by
  obtain ⟨C,h⟩ := regular_profiles_all T hk he hR hd
  exact actual_of_approximation ok sol hk he hd h.toProfiles
    (actual_profile_approximation ok sol hk he hR hd T)

theorem actual_raw_stops (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hR : 0 < R) (hd : 0 < δ) (T : ℝ≥0) :
    RawStops r γ K e R δ T P μ X a :=
  raw_actual ok sol hk he hd (actual_moving_all ok sol hk he hR hd T)

theorem actual_ordinary_stops (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hR : 0 < R) (hd : 0 < δ) (T : ℝ≥0) :
    OrdinaryStops r γ K e R δ T P μ X a := by
  obtain ⟨τ,hτ,hdec⟩ := actual_raw_stops ok sol hk he hR hd T
  exact ⟨τ,hτ,scheme_drift_integrable ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩
    sol hk he hd T R,hdec⟩

/-- The exact original bounded-shift interface at arbitrary T.
Both per-horizon branches and the deterministic approximation are proved. -/
theorem actual_test_input (ok : RootAux.Admissible α γ) (r : Regularization α)
    (T : ℝ≥0) : TestInput.{u} ok r T :=
  test_of_parts ok (smooth_input_all T) (White.branch ok r T) (stable_branch11 ok)

theorem actual_raw_ito (ok : RootAux.Admissible α γ) (r : Regularization α)
    (T : ℝ≥0) : RawIto.{u} r γ T :=
  test_raw ok (actual_test_input ok r T)

theorem actual_test_family (ok : RootAux.Admissible α γ) : TestFamily.{u} ok :=
  joined_test_family ok (fun T _ _ => smooth_input_all T) (White.branchFamily ok)

theorem actual_stop_input (ok : RootAux.Admissible α γ) : Input.{u} α γ :=
  identified_input ok (family ok (actual_test_family ok))

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
