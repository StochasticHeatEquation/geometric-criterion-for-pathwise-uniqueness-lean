import DotL30Error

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
universe u
variable {α γ H C₀ : ℝ} {E : Type} [MeasurableSpace E]


open Unified.Laplace30 (Regularization Vanishing)

/-- One real error function of the finite query family and the
regularization. The same function works on every sequence. -/
theorem localized (ok : RootAux.Admissible α γ)
    (hH : horizon 1 γ ≤ H)
    (br : ∃ c C, 0 < c ∧ 0 < C ∧ Half.{u} α γ c C)
    (ito : LowerRoute.{u} α γ)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : AllCorrelation.{u} α γ) :
    ∃ (R : ℝ) (ε : ℝ≥0) (c : ℝ) (e : Set Query → Fixed α → ℝ),
      8 ≤ R ∧ 0 < ε ∧ 0 < c ∧ ∀ S : Set Query, S.Finite →
      (∀ b : Fixed α, 0 ≤ e S b) ∧ Tendsto (e S) (regularLimit α) (𝓝 0) ∧
      ∀ᶠ b in regularLimit α, PriceBound.{u} γ H C₀ R ε c S (e S b) b := by
  obtain ⟨R,ε,c,hR,he,hc,h⟩ := uniform ok hH (le_max_right C₀ 0) br ito pass cor
  refine ⟨R,ε,c,error.{u} γ H C₀ R ε c,hR,he,hc,?_⟩
  intro S hs
  refine ⟨fun b => error_nonneg b,uniform_error ?_⟩
  intro δ hd
  obtain ⟨n,hn⟩ := h S hs δ hd
  refine ⟨n,?_⟩
  intro b hb t ht μ ν hm
  exact hn b hb t ht μ ν (hm.trans (le_max_left _ _))

/-- Unfolded conclusion on physical SchemePath pairs. Both the small
noise parameter and the exhausting intervals are allowed to vary. -/
theorem vanishing (ok : RootAux.Admissible α γ)
    (hH : horizon 1 γ ≤ H)
    (br : ∃ c C, 0 < c ∧ 0 < C ∧ Half.{u} α γ c C)
    (ito : LowerRoute.{u} α γ)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : AllCorrelation.{u} α γ) :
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
                (Y t.v ω).toMeasure.real (Metric.ball (0:ℝ) (R/4))) / t.η))) ∂P := by
  obtain ⟨R,ε,c,e,hR,he,hc,h⟩ := localized (C₀:=C₀) ok hH br ito pass cor
  refine ⟨R,ε,c,fun S r => e S (fixed r),hR,he,hc,?_⟩
  intro S hs r hr
  obtain ⟨hn,hl,hb⟩ := h S hs
  have hv := vanishing_limit hr
  exact ⟨fun i => hn _,hl.comp hv,hv.eventually hb⟩

end Link30
end DotIntegrals.Localized
end
