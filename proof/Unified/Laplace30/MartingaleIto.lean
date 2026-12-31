import Unified.Laplace30.MartingaleStops

/-! At a localizing sequence, the remaining stochastic hypothesis is
the martingale property for the difference of the actual payoff and
its actual drift. Thus no expectation or centering is assumed. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

variable {α γ e K R η δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω} {μ : State}


def LocalMartingaleIdentity (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0)
    (P : Measure Ω) (F : Filtration ℝ≥0 m) (μ : State)
    (X : Paths.Process Ω) (a : Paths.Field Ω) : Prop :=
  ∃ τ : ℕ → Ω → ℝ≥0, (∀ᵐ ω ∂P, ∀ᶠ n in atTop, τ n ω = T) ∧
    ∀ n, let g := stoppedRate r γ K e R δ T X a (τ n)
    AEStronglyMeasurable (Function.uncurry g)
      (((volume : Measure ℝ).restrict (Ioc δ ((T:ℝ)+δ))).prod P) ∧
    (∃ C : ℝ, ∀ᵐ ω ∂P, IntegrableOn (fun v => g v ω) (Ioc δ ((T:ℝ)+δ)) ∧
      (∫ v in Ioc δ ((T:ℝ)+δ), |g v ω|) ≤ C) ∧
    Martingale (centeredStop T δ (payoff (V K e R ((T:ℝ)+δ)) μ)
      (stoppedValue K e R δ T X (τ n)) g) F P

def MartingaleIto (r : Regularization α) (γ : ℝ) (T : ℝ≥0) : Prop :=
  ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
    (D : ClockRoot.Driver Q F α) (μ : State) (X : Paths.Process Ω) (a : Paths.Field Ω),
    SchemePath D r.scheme γ μ X a → ∀ K e R δ : ℝ,
    0 < K → 0 < e → 0 < R → 0 < δ → δ ≤ 1 →
    LocalMartingaleIdentity r γ K e R δ T Q F μ X a

theorem LocalMartingaleIdentity.raw (h : LocalMartingaleIdentity r γ K e R δ T P F μ X a)
    (sol : SchemePath D r.scheme γ μ X a) : RawStops r γ K e R δ T P μ X a := by
  obtain ⟨τ,htau,hi⟩ := h
  refine ⟨τ,htau,?_⟩
  intro n
  refine stopped_decomposition (hi n).1 (hi n).2.1 ?_ (hi n).2.2
  filter_upwards [(scheme_data sol).initial] with ω hω
  simp [stoppedValue,hω]

theorem MartingaleIto.raw (h : MartingaleIto.{u} r γ T) :
    RawIto.{u} r γ T := by
  intro Ω m Q ip F iF jF D μ X a hs K e R δ hK he hR hd h1
  exact (h Ω Q F D μ X a hs K e R δ hK he hR hd h1).raw hs

end Unified.Laplace30.Coarse
