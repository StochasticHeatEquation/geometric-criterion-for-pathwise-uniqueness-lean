import DotL11Moving
import DotL11Downstream

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
universe u
set_option maxHeartbeats 1600000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]

/-- The prescribed scalar stochastic integral. All arguments determining the
integrand are fixed by the original weak solution and its physical cut. -/
def scalar {α : ℝ} (D : ClockRoot.Driver P F α) {H : ℝ≥0 → Ω → ℝ → ℝ}
    (hp : PredictableField F H) {B : ℝ≥0∞} (hf : B ≠ ∞) :
    (∀ t ω, Tail.clock α 0 t H ω ≤ B) → ℝ≥0 → Ω → ℝ :=
  match D with
  | .white W => fun h t ω => Real.sqrt 2 * localIntegral W hp (square_of_clock hf h) t ω
  | .marked J => fun h => J.integral (marks_cost hp hf h) (marks_pred hp)

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}

def actualNoise (ok : RootAux.Admissible α γ) (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) (R : ℝ) (T : ℝ≥0) (n : ℕ) :=
  scalar D (signal_pred (scheme_data sol).predictable r γ K e R δ T n)
    (signalCost_ne α K e δ n)
    (signal_clock ok r (scheme_data sol).predictable hk he hd R T n)

theorem log_of_actual (ok : RootAux.Admissible α γ) (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) {n : ℕ}
    (h : MovingTest P K e R δ T μ X a n (actualNoise ok sol hk he hd R T n)) :
    ∃ L, DriverLog D L ∧ LogRead P r γ K e R δ T μ X a n L := by
  have hw := weak_of_moving ok sol hk he hd h
  have hp := signal_pred (scheme_data sol).predictable r γ K e R δ T n
  have hb := signal_clock ok r (scheme_data sol).predictable hk he hd R T n
  cases D with
  | white W =>
    exact white_read W n hp (signalCost_ne 2 K e δ n) hb hw
  | @marked i J =>
    exact marked_read J n hp (fun _ _ _ => signal_nonneg hk hd _ _ _ n)
      (signalCost_ne i.val K e δ n) hb hw

theorem raw_actual (ok : RootAux.Admissible α γ) (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (h : ∀ n, MovingTest P K e R δ T μ X a n (actualNoise ok sol hk he hd R T n)) :
    RawStops r γ K e R δ T P μ X a :=
  raw_log ok sol hk he hd (fun n => log_of_actual ok sol hk he hd (h n))

/-- Individual quantified input for one regularization, including both drivers. -/
def TestInput (ok : RootAux.Admissible α γ) (r : Regularization α) (T : ℝ≥0) : Prop :=
  ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
    (D : ClockRoot.Driver Q F α) (μ : Unified.Laplace30.State)
    (X : Paths.Process Ω) (a : Paths.Field Ω)
    (sol : SchemePath D r.scheme γ μ X a) (K e R δ : ℝ)
    (hk : 0 < K) (he : 0 < e) (_ : 0 < R) (hd : 0 < δ) (_ : δ ≤ 1),
    ∀ n, MovingTest Q K e R δ T μ X a n (actualNoise ok sol hk he hd R T n)

theorem identification (ok : RootAux.Admissible α γ) (h : TestInput.{u} ok r T) :
    Identification.{u} r γ T := by
  intro Ω m Q ip F iF jF D μ X a hs K e R δ hK he hR hd h1
  exact Or.inl fun n => log_of_actual ok hs hK he hd
    (h Ω Q F D μ X a hs K e R δ hK he hR hd h1 n)

theorem test_raw (ok : RootAux.Admissible α γ) (h : TestInput.{u} ok r T) :
    RawIto.{u} r γ T :=
  identified_raw ok (identification ok h)

open Unified.Local16.Strong

def TestFamily (ok : RootAux.Admissible α γ) : Prop :=
  ∀ T : ℝ≥0, 1 ≤ T → T ≤ 2 → ∀ᶠ b in regularLimit α,
    TestInput.{u} ok (ofFixed b) T

theorem family (ok : RootAux.Admissible α γ) (h : TestFamily.{u} ok) : Family.{u} α γ :=
  fun T hT hT' => (h T hT hT').mono fun _ hb => identification ok hb

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt

namespace Unified.VisitPair.L11
open DotIntegrals.Localized (horizon)
open DotIntegrals.Localized.Link30 (Comparison)
open DotIntegrals.Localized.Link30.FixedGrid (PairInput UpperInput)
open DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
variable {α γ H : ℝ}

theorem moving_local_input (ok : RootAux.Admissible α γ) (hH : horizon 1 γ ≤ H)
    (br : UpperInput.{u} α γ ∨ Descent.{u} α γ)
    (h : Tilt.TestFamily.{u} ok)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : PairInput.{u} α γ) :
    ∀ C : ℝ, 0 < C → ∃ R ε B, 8 ≤ R ∧ 0 < ε ∧ 0 < B ∧ LocalInput.{u} α γ H C R ε B :=
  identified_local_input ok hH br (Tilt.family ok h) pass cor

end Unified.VisitPair.L11
end
