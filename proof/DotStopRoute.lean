import DotStopBound
import DotStopMeas

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}

/-- The centered process uses the actual solution on its original space.
There is no auxiliary driving noise or replacement law in this definition. -/
def centered (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0)
    (μ : Unified.Laplace30.State) (X : Paths.Process Ω) (a : Paths.Field Ω) (n : ℕ) :=
  centeredStop T δ (Unified.Laplace30.payoff (V K e R ((T:ℝ)+δ)) μ)
    (Unified.Laplace30.Coarse.stoppedValue K e R δ T X (cut a T n))
    (stoppedRate r γ K e R δ T X a (cut a T n))

/-- For this canonical cut only martingality is needed from the stochastic
identity. The variation estimate and all measurability inputs are internal. -/
theorem from_centered (ok : RootAux.Admissible α γ)
    (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (mart : ∀ n, Martingale (centered r γ K e R δ T μ X a n) F P) :
    LocalMartingaleIdentity r γ K e R δ T P F μ X a := by
  refine ⟨cut a T,exhausted sol T,?_⟩
  intro n
  have hm := rate_meas sol K e R δ T n
  exact ⟨hm,⟨factor α K e δ * (n:ℝ),
    variation ok r (scheme_data sol).predictable hk he hd R T X n hm⟩,mart n⟩

def CenteredInput (r : Regularization α) (γ : ℝ) (T : ℝ≥0) : Prop :=
  ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
    (D : ClockRoot.Driver Q F α) (μ : Unified.Laplace30.State)
    (X : Paths.Process Ω) (a : Paths.Field Ω),
    SchemePath D r.scheme γ μ X a → ∀ K e R δ : ℝ,
    0 < K → 0 < e → 0 < R → 0 < δ → δ ≤ 1 →
    ∀ n, Martingale (centered r γ K e R δ T μ X a n) F Q

theorem engine (ok : RootAux.Admissible α γ) (ci : CenteredInput.{u} r γ T) :
    MartingaleIto.{u} r γ T := by
  intro Ω m Q ip F iF jF D μ X a hs K e R δ hK he hR hd h1
  exact from_centered ok hs hK he hd (ci Ω Q F D μ X a hs K e R δ hK he hR hd h1)

theorem raw (ok : RootAux.Admissible α γ) (ci : CenteredInput.{u} r γ T) :
    RawIto.{u} r γ T :=
  (engine ok ci).raw

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
