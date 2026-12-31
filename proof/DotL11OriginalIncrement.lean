import DotL11ActualOrder
import DotL11ActualDescent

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

theorem actual_uniform_bridge (ok : RootAux.Admissible α γ) :
    Unified.Laplace30.Coarse.UniformBridge.{u} α γ := by
  obtain ⟨c,C,hc,hC,h⟩ := PhysicalStop.actual_descent_all.{u} ok
  exact ⟨c,C,hc,hC,fun r T ht _ =>
    (h r T (NNReal.coe_pos.mp (zero_lt_one.trans_le ht))).half⟩

theorem actual_ordinary_formula (ok : RootAux.Admissible α γ) :
    Unified.Laplace30.Coarse.OrdinaryFormula.{u} α γ :=
  fun r T _ _ => PhysicalStop.Tilt.actual_raw_ito ok r T

/-- Uniform on the whole regularization filter, without selecting a
sequence of coefficients. Constants precede every finite query set. -/
theorem original_grid_limit (ok : RootAux.Admissible α γ)
    (hH : horizon 1 γ ≤ H) :
    ∃ (R : ℝ) (ε : ℝ≥0) (c : ℝ) (e : Set Query → Fixed α → ℝ),
      8 ≤ R ∧ 0 < ε ∧ 0 < c ∧ ∀ S : Set Query, S.Finite →
      (∀ b : Fixed α, 0 ≤ e S b) ∧ Tendsto (e S) (regularLimit α) (𝓝 0) ∧
      ∀ᶠ b in regularLimit α, PriceBound.{u} γ H C₀ R ε c S (e S b) b :=
  actual_grid_limit (C₀:=C₀) ok hH (Or.inr (PhysicalStop.actual_descent ok))
    (actual_comparison ok) (actual_pair_input ok)

theorem original_grid_vanishing (ok : RootAux.Admissible α γ)
    (hH : horizon 1 γ ≤ H) :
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
  actual_grid_vanishing (C₀:=C₀) ok hH (Or.inr (PhysicalStop.actual_descent ok))
    (actual_comparison ok) (actual_pair_input ok)

/-- Uniform on each finite set, with an explicit common exhaustion
threshold. The threshold controls every start and every noise space. -/
theorem original_threshold (ok : RootAux.Admissible α γ) (hH : horizon 1 γ ≤ H) :
    ∃ (R : ℝ) (ε : ℝ≥0) (c : ℝ), 8 ≤ R ∧ 0 < ε ∧ 0 < c ∧
      ∀ S : Set Query, S.Finite → ∀ δ : ℝ, 0 < δ →
        ∃ n : ℕ, ∀ b : Fixed α, b.ξ ≤ 1/((n:ℝ)+1) → Icc (-(n:ℝ)) (n:ℝ) ⊆ b.A →
          PriceBound.{u} γ H C₀ R ε c S δ b := by
  obtain ⟨R,ε,c,e,hR,he,hc,h⟩ := original_grid_limit.{u} (C₀:=C₀) ok hH
  refine ⟨R,ε,c,hR,he,hc,?_⟩
  intro S hS δ hδ
  obtain ⟨_,lim,hb⟩ := h S hS
  obtain ⟨n,hn⟩ := eventually_regular.mp ((lim.eventually (gt_mem_nhds hδ)).and hb)
  refine ⟨n,?_⟩
  intro b hb₁ hb₂ t ht μ ν hμ hs hν hm Ξ m P ip F iF jF D Y X y x hy hx
  obtain ⟨lt,price⟩ := hn b ⟨hb₁,hb₂⟩
  exact (sub_le_sub_left lt.le _).trans (price t ht μ ν hμ hs hν hm D hy hx)

end FixedGrid
end Link30

open Link30 (fixed)
open Link30.FixedGrid (original_grid_vanishing)
open Unified.Laplace30 (Regularization Vanishing)
universe u
variable {α γ H C₀ : ℝ}

/-- The original localized Laplace increment, with Z' the actual
nonnegative difference measure and the complete vanishing error.
No positive lower bound is imposed on the mass of the increment. -/
theorem localized_laplace_increment_proof
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : max 32 (7168/(1-γ)) ≤ H) :
    ∃ (R : ℝ) (ε : ℝ≥0) (c : ℝ) (e : Set Query → Regularization α → ℝ),
      8 ≤ R ∧ 0 < ε ∧ 0 < c ∧ ∀ S : Set Query, S.Finite →
      ∀ r : ℕ → Regularization α, Vanishing r →
      (∀ i, 0 ≤ e S (r i)) ∧ Tendsto (fun i => e S (r i)) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ t ∈ S, ∀ μ ν : State, (∫ z, heatKernel H z ∂μ.toMeasure) ≤ C₀ →
        ν.toMeasure (Icc (-1:ℝ) 1)ᶜ = 0 → 0 < ν.mass → ν.mass ≤ 1 →
        ∀ {Ξ : Type u} [m' : MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
          {L : Filtration ℝ≥0 m'} [L.IsComplete P] [L.IsRightContinuous]
          (D : ClockRoot.Driver P L α) {Y X : Paths.Process Ξ} {y x : Paths.Field Ξ},
          SchemePath D (r i).scheme γ μ Y y → SchemePath D (r i).scheme γ (μ+ν) X x →
          c * (ν.mass:ℝ) - e S (r i) ≤
            ∫ ω, Real.exp (-((Y t.v ω).toMeasure.real (Metric.ball (0:ℝ) R) / t.η +
              (ε:ℝ) * ∫ z, heatKernel 2 z ∂(Y t.v ω).toMeasure)) *
              (1 - Real.exp (-(((X t.v ω).toMeasure -
                (Y t.v ω).toMeasure).real (Metric.ball (0:ℝ) (R/4)) / t.η))) ∂P := by
  have ok : RootAux.Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  have hH' : horizon 1 γ ≤ H := by simpa only [horizon,mul_one] using hH
  obtain ⟨R,ε,c,e,hR,he,hc,h⟩ := original_grid_vanishing.{u} (C₀:=C₀) ok hH'
  refine ⟨R,ε,c,e,hR,he,hc,?_⟩
  intro S hS r hr
  obtain ⟨hn,lim,hb⟩ := h S hS r hr
  refine ⟨hn,lim,?_⟩
  filter_upwards [hb] with i hi
  intro t ht μ ν hμ hs hν hm Ξ m P ip F iF jF D Y X y x hy hx
  have ord := Unified.Local16.Strong.pathwise_order (d:=D) (b:=fixed (r i)) hy hx
    (Measure.le_add_right le_rfl)
  refine le_of_le_of_eq (hi t ht μ ν hμ hs hν hm D hy hx) (integral_congr_ae ?_)
  filter_upwards [ord] with ω hω
  have eq : ((X t.v ω).toMeasure - (Y t.v ω).toMeasure).real (Metric.ball (0:ℝ) (R/4)) =
      (X t.v ω).toMeasure.real (Metric.ball (0:ℝ) (R/4)) -
      (Y t.v ω).toMeasure.real (Metric.ball (0:ℝ) (R/4)) :=
    gap_mass (p:=(Y t.v ω,X t.v ω)) (hω t.v) _
  rw [eq]

end DotIntegrals.Localized

namespace Unified.VisitPair.L11
open DotIntegrals.Localized (horizon)
open DotIntegrals.Localized.Link30 (actual_comparison actual_pair_input)
open DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop (actual_descent)
universe u
variable {α γ H : ℝ}

theorem original_local_input (ok : RootAux.Admissible α γ) (hH : horizon 1 γ ≤ H) :
    ∀ C : ℝ, 0 < C → ∃ R ε B, 8 ≤ R ∧ 0 < ε ∧ 0 < B ∧ LocalInput.{u} α γ H C R ε B :=
  actual_local_input ok hH (Or.inr (actual_descent ok)) (actual_comparison ok) (actual_pair_input ok)

end Unified.VisitPair.L11
end
