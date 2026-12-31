import DotL11ActualMoving

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

open Unified.Local17.Physical (powerIndex)
open Unified.Laplace30 (SchemeTerminal ofFixed readLaw Passage22)
open Unified.Laplace30.Coarse (fullPrice windowPrice reader_lower reader_upper reader_short
  coarseRate coarseRate_pos LocalizedIto RawIto BridgeHalf raw_coarse_lower window_price_eq)
namespace Link30
namespace FixedGrid
universe u
variable {α γ H C₀ : ℝ} {E : Type} [MeasurableSpace E]


open Unified.Laplace30 (Regularization Vanishing)

theorem actual_stops (ok : RootAux.Admissible α γ) : Stops.{u} α γ :=
  PhysicalStop.stops ok (PhysicalStop.Tilt.actual_stop_input ok)

theorem actual_grid_limit (ok : RootAux.Admissible α γ)
    (hH : horizon 1 γ ≤ H)
    (br : UpperInput.{u} α γ ∨ PhysicalStop.Descent.{u} α γ)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : PairInput.{u} α γ) :
    ∃ (R : ℝ) (ε : ℝ≥0) (c : ℝ) (e : Set Query → Fixed α → ℝ),
      8 ≤ R ∧ 0 < ε ∧ 0 < c ∧ ∀ S : Set Query, S.Finite →
      (∀ b : Fixed α, 0 ≤ e S b) ∧ Tendsto (e S) (regularLimit α) (𝓝 0) ∧
      ∀ᶠ b in regularLimit α, PriceBound.{u} γ H C₀ R ε c S (e S b) b :=
  grid_limit (C₀:=C₀) ok hH (br.elim id PhysicalStop.upper_input) (actual_stops ok) pass cor

theorem actual_grid_vanishing (ok : RootAux.Admissible α γ)
    (hH : horizon 1 γ ≤ H)
    (br : UpperInput.{u} α γ ∨ PhysicalStop.Descent.{u} α γ)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : PairInput.{u} α γ) :
    ∃ (R : ℝ) (ε : ℝ≥0) (c : ℝ) (e : Set Query → Regularization α → ℝ),
      8 ≤ R ∧ 0 < ε ∧ 0 < c ∧ ∀ S : Set Query, S.Finite →
      ∀ r : ℕ → Regularization α, Vanishing r →
      (∀ i, 0 ≤ e S (r i)) ∧ Tendsto (fun i => e S (r i)) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ t ∈ S, ∀ μ ν : State, avg H μ ≤ C₀ →
        ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → 0 < ν.mass → ν.mass ≤ 1 →
        ∀ {Ξ : Type u} [m' : MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
          {L : Filtration ℝ≥0 m'} [L.IsComplete P] [L.IsRightContinuous]
          (D : ClockRoot.Driver P L α) {Y X : Paths.Process Ξ} {y x : Paths.Field Ξ},
          SchemePath D (r i).scheme γ μ Y y → SchemePath D (r i).scheme γ (μ+ν) X x →
          c * (ν.mass:ℝ) - e S (r i) ≤
            ∫ ω, Real.exp (-((Y t.v ω).toMeasure.real (Metric.ball (0:ℝ) R) / t.η +
              (ε:ℝ) * ∫ z, heatKernel 2 z ∂(Y t.v ω).toMeasure)) *
              (1 - Real.exp (-(((X t.v ω).toMeasure.real (Metric.ball (0:ℝ) (R/4)) -
                (Y t.v ω).toMeasure.real (Metric.ball (0:ℝ) (R/4))) / t.η))) ∂P :=
  grid_vanishing (C₀:=C₀) ok hH (br.elim id PhysicalStop.upper_input) (actual_stops ok) pass cor

end FixedGrid
end Link30
end DotIntegrals.Localized

namespace Unified.VisitPair.L11
open DotIntegrals.Localized (horizon)
open DotIntegrals.Localized.Link30 (Comparison)
open DotIntegrals.Localized.Link30.FixedGrid (PairInput UpperInput)
open DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
variable {α γ H : ℝ}

theorem actual_local_input (ok : RootAux.Admissible α γ) (hH : horizon 1 γ ≤ H)
    (br : UpperInput.{u} α γ ∨ Descent.{u} α γ)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : PairInput.{u} α γ) :
    ∀ C : ℝ, 0 < C → ∃ R ε B, 8 ≤ R ∧ 0 < ε ∧ 0 < B ∧ LocalInput.{u} α γ H C R ε B :=
  stopped_local_input ok hH br (Tilt.actual_stop_input ok) pass cor

end Unified.VisitPair.L11
end
