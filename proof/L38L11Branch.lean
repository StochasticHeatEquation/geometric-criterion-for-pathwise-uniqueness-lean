import L38L11Evolution
import L38L11Drift

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open SHEClosed.Actual (amplitude)
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.White
universe u
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization 2}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State} {f q : ℕ → Shape} {C : ℝ}


/-- The same J as in noise_limit. The finite variation part is evaluated
    at the minimum of the backward clock and the physical stopping time. -/
theorem smooth_identity (sol : SchemePath (.white W) r.scheme γ μ X a)
    (h : RegularProfiles K e R δ T f q C) (n : ℕ) :
    SmoothIdentity P T δ μ X a n f q (J sol T δ n f) := by
  intro j s hs
  obtain ⟨ψ,L,hr,hq⟩ := h.regular j
  let t := clock ((T:ℝ)+δ) s
  filter_upwards [evolution sol hr (test_good h.toProfiles j),
    J_stopped sol h.toProfiles n j t,drift sol h.toProfiles hs n j hr hq] with ω hd hj hb
  have ht : min t (cut a T n ω) ≤ T := (min_le_right ..).trans (cut_le a T n ω)
  have hread := hd _ ht
  rw [sub_zero] at hread
  rw [hj,hb,sub_eq_add_neg,neg_neg,add_right_comm]
  exact hread

theorem approximation (ok : RootAux.Admissible 2 γ)
    (sol : SchemePath (.white W) r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : RegularProfiles K e R δ T f q C) :
    Approximation ok sol hk he hd R T f q :=
  fun n => ⟨J sol T δ n f,smooth_identity sol h n,noise_limit ok sol hk he hd h.toProfiles n⟩

theorem branch {α : ℝ} (ok : RootAux.Admissible α γ) (r : Regularization α) (T : ℝ≥0) :
    Branch.{u} ok r T (α = 2) := by
  intro hα Ω m Q ip F iF jF D
  cases D with
  | white W =>
    intro μ X a sol K e R δ hk he _ hd _ f q C h
    exact approximation ok sol hk he hd h
  | @marked η N =>
    exact ((ne_of_lt η.property.2) hα).elim

/-- The original Gaussian branch, uniformly in the regularization.
    No additional condition on the solution or the profile family. -/
theorem branchFamily {α : ℝ} (ok : RootAux.Admissible α γ) :
    BranchFamily.{u} ok (α = 2) := by
  intro T _ _
  exact Eventually.of_forall fun _ => branch ok _ T

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.White
