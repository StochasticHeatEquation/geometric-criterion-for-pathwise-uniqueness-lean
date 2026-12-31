import DotL11CommonFamily
import DotL11StableReading11

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 480000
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

open Unified.Stable StableMoving11

variable {i : Stable.Index} {M : MarkedPRM i P F} {ρ : Regularization i.val}

/-- The original signed, compensated L01 integral and the common path
functional agree simultaneously for every approximant, cost cap and time.
The evaluation at the physical cut keeps the endpoint jump. -/
theorem stable_canonical_eq (sol : SchemePath (ClockRoot.Driver.marked M) ρ.scheme γ μ X a)
    (h : RegularProfiles K e R δ T f q C) :
    ∀ᵐ ω ∂P, ∀ n j t, smoothNoise M sol h.toProfiles n j t ω =
      canonicalSequence T δ μ X a n f q j t ω := by
  obtain ⟨G,U,op,hc,hU⟩ := stable_reading sol h.toProfiles
  filter_upwards [ae_all_iff.mpr (smooth_residual sol h op hU),
    ae_all_iff.mpr (fun n => ae_all_iff.mpr
      (fun j => smooth_noise_eq_stopped sol h.toProfiles n j (hc j)))]
    with ω hw he n j t
  rw [he n j t,min_comm]
  exact hw j _ ((min_le_right ..).trans (cut_le a T n ω))

/-- The witness J is literally the L01 stopped integral in both components. -/
theorem stable_same_pair (ok : RootAux.Admissible i.val γ)
    (sol : SchemePath (ClockRoot.Driver.marked M) ρ.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : RegularProfiles K e R δ T f q C) (n : ℕ) :
    SmoothIdentity P T δ μ X a n f q (smoothNoise M sol h.toProfiles n) ∧
    NoiseLimit P T δ (smoothNoise M sol h.toProfiles n) (actualNoise ok sol hk he hd R T n) := by
  obtain ⟨G,U,op,_,_⟩ := stable_reading sol h.toProfiles
  refine ⟨stopped_identification sol h op (residual_reading sol h op) ?_,
    smooth_noiseLimit ok sol hk he hd h.toProfiles n⟩
  intro j t _
  exact (stable_canonical_eq sol h).mono (fun ω hh => (hh n j t).symm)

/-- The same two conclusions hold for the common witness without any
additional single-reader assumption on the marked branch. -/
theorem stable_canonical_pair (ok : RootAux.Admissible i.val γ)
    (sol : SchemePath (ClockRoot.Driver.marked M) ρ.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : RegularProfiles K e R δ T f q C) (n : ℕ) :
    SmoothIdentity P T δ μ X a n f q (canonicalSequence T δ μ X a n f q) ∧
    NoiseLimit P T δ (canonicalSequence T δ μ X a n f q) (actualNoise ok sol hk he hd R T n) := by
  obtain ⟨hw,hl⟩ := stable_same_pair ok sol hk he hd h n
  constructor
  · intro j s hs
    filter_upwards [hw j s hs,stable_canonical_eq sol h] with ω he he'
    rwa [← he' n j (clock ((T:ℝ)+δ) s)]
  intro s hs
  exact TendstoInMeasure.congr
    (fun j => (stable_canonical_eq sol h).mono
      (fun ω hh => hh n j (clock ((T:ℝ)+δ) s))) EventuallyEq.rfl (hl s hs)

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
