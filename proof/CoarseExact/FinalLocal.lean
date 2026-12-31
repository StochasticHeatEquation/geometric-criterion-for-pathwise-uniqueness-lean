import CoarseExact.ActualSemimartingale
import CoarseExact.LocalPath
import CoarseExact.ExactDrift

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

/-- Original coarse exponential minus its actual density drift is a local
martingale on every deterministic horizon. This describes the single
ordinary trajectory; its localizers are increasing, exhaust the horizon,
and stop the same process. Only the physical moving test read is still
needed, supplied by the two ordinary noise branches and smooth profiles. -/
theorem ordinary_local_semimartingale (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a) (hk : 0 < K) (he : 0 < e) (hR : 0 < R)
    (hd : 0 < δ)
    (h : ∀ n, MovingTest P K e R δ T μ X a n (actualNoise ok sol hk he hd R T n)) :
    (∀ ω, Monotone (fun n : ℕ => cut a T n ω)) ∧
    (∀ n, IsStoppingTime F (fun ω => (cut a T n ω : WithTop ℝ≥0))) ∧
    (∀ᵐ ω ∂P, ∀ᶠ n in atTop, cut a T n ω = T) ∧
    (∀ n, Martingale (fun (t : ℝ≥0) ω =>
      ordinaryCompensated r γ K e R δ T X a (min t (cut a T n ω)) ω) F P) ∧
    (∀ᵐ ω ∂P, IntegrableOn
      (fun v => stoppedRate r γ K e R δ T X a (fun _ => T) v ω) (Ioc δ ((T:ℝ)+δ))) := by
  obtain ⟨hstop,hex,hM⟩ := actual_local_semimartingale ok sol hk he hd h
  refine ⟨cut_monotone a T,hstop,hex,?_,ordinary_drift_integrable ok sol hk he hd⟩
  intro n
  have heq : (fun t : ℝ≥0 => compensatedValue ((T:ℝ)+δ)
      (Unified.Laplace30.Coarse.stoppedValue K e R δ T X (cut a T n))
      (stoppedRate r γ K e R δ T X a (cut a T n))
      ((T:ℝ)+δ-min t T)) =
      (fun (t : ℝ≥0) ω => ordinaryCompensated r γ K e R δ T X a (min t (cut a T n ω)) ω) := by
    funext t ω
    exact ordinary_stop_eq a t ω n
  rw [← heq]
  exact hM n

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.ordinary_local_semimartingale
