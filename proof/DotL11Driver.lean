import DotL11PhysicalTilt
import DotL11Densities
import DotL11Parts

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt
open Unified.Gaussian.WalshExp Unified.Stable

/-- A logarithm from the prescribed driver, without a change of law. -/
def DriverLog (D : ClockRoot.Driver P F α) (L : ℝ≥0 → Ω → ℝ) : Prop :=
  match D with
  | .white W => ∃ (H : ℝ≥0 → Ω → ℝ → ℝ) (h : PredictableField F H)
      (hl : LocallySquareIntegrable P H) (k : ℕ), L = cutLog W h hl k
  | .marked (δ:=i) J => ∃ (g : Ω × Point → ℝ) (I : ℝ≥0 → Ω → ℝ),
      Compensated J g I ∧ (∀ z, 0 ≤ g z) ∧
      (∀ t, ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᵐ ω ∂P, spent i g ω t ≤ K) ∧
      L = fun t ω => -I t ω - Unified.Stable.Laplace.area i g t ω

variable {r : Regularization α} {D : ClockRoot.Driver P F α}

theorem driver_martingale {L : ℝ≥0 → Ω → ℝ} (h : DriverLog D L) (A : ℝ) :
    Martingale (fun t ω => A * Real.exp (L t ω)) F P := by
  cases D with
  | white W =>
    obtain ⟨H,hp,hl,k,rfl⟩ := h
    exact (white_martingale W hp hl k).smul A
  | marked J =>
    obtain ⟨g,I,hi,hn,hb,rfl⟩ := h
    exact (marked_martingale hi hn hb).smul A

def start (K e R δ : ℝ) (T : ℝ≥0) (μ : Unified.Laplace30.State) :=
  obs (V K e R ((T:ℝ)+δ)) μ

/-- The weak scalar equality is evaluated at each deterministic time,
with the final jump included in both the state and the stochastic integral. -/
def LogRead (P : Measure Ω) (r : Regularization α) (γ K e R δ : ℝ)
    (T : ℝ≥0) (μ : Unified.Laplace30.State) (X : Paths.Process Ω) (a : Paths.Field Ω)
    (n : ℕ) (L : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ s ∈ Icc δ ((T:ℝ)+δ), ∀ᵐ ω ∂P,
    level K e R δ T X a n (clock ((T:ℝ)+δ) s) ω =
      start K e R δ T μ - L (clock ((T:ℝ)+δ) s) ω -
        primitive ((T:ℝ)+δ) (price r γ K e R δ T a n) s ω

omit [IsProbabilityMeasure P] in
theorem matches_exp {n : ℕ} {L : ℝ≥0 → Ω → ℝ}
    (h : LogRead P r γ K e R δ T μ X a n L) :
    Matches P r γ K e R δ T X a n
      (fun t ω => Real.exp (-start K e R δ T μ) * Real.exp (L t ω)) := by
  intro s hs
  filter_upwards [h s hs] with ω hw
  change Real.exp (-level K e R δ T X a n (clock ((T:ℝ)+δ) s) ω) = _
  rw [hw,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem raw_log (ok : RootAux.Admissible α γ) (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : ∀ n : ℕ, ∃ L, DriverLog D L ∧ LogRead P r γ K e R δ T μ X a n L) :
    RawStops r γ K e R δ T P μ X a := by
  refine raw_tilt ok sol hk he hd (fun n => ?_)
  obtain ⟨L,hL,hx⟩ := h n
  exact ⟨_,driver_martingale hL _,matches_exp hx⟩

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
