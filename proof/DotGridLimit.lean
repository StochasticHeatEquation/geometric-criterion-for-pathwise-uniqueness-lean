import DotGridPhysical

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

theorem grid_limit (ok : RootAux.Admissible α γ)
    (hH : horizon 1 γ ≤ H)
    (br : UpperInput.{u} α γ)
    (ito : Stops.{u} α γ)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : PairInput.{u} α γ) :
    ∃ (R : ℝ) (ε : ℝ≥0) (c : ℝ) (e : Set Query → Fixed α → ℝ),
      8 ≤ R ∧ 0 < ε ∧ 0 < c ∧ ∀ S : Set Query, S.Finite →
      (∀ b : Fixed α, 0 ≤ e S b) ∧ Tendsto (e S) (regularLimit α) (𝓝 0) ∧
      ∀ᶠ b in regularLimit α, PriceBound.{u} γ H C₀ R ε c S (e S b) b := by
  by_cases ex : ∃ (Ξ : Type u) (m' : MeasurableSpace Ξ) (P : Measure Ξ)
      (_ : IsProbabilityMeasure P) (L : Filtration ℝ≥0 m') (_ : L.IsComplete P)
      (_ : L.IsRightContinuous), Nonempty (ClockRoot.Driver P L α)
  · obtain ⟨Ξ,m',P,hp,L,hL,hL',D⟩ := ex
    obtain ⟨D⟩ := D
    letI := m'
    letI := hp
    letI := hL
    letI := hL'
    obtain ⟨d,_,_,_,A,mA,ρ,f,_,_,h⟩ := physical_grid (C₀:=C₀) ok hH br ito pass cor D
    letI := mA
    let p := tuning d
    refine ⟨p.R,p.ε,p.slope,fun S b => residual p S (ρ b) (f b),
      p.hr,p.he,p.slope_pos,?_⟩
    intro S hs
    exact ⟨fun _ => residual_nonneg _ _ _ _,h S hs⟩
  · refine ⟨8,1,1,fun _ _ => 0,le_rfl,zero_lt_one,zero_lt_one,?_⟩
    intro S _
    refine ⟨fun _ => le_rfl,tendsto_const_nhds,Eventually.of_forall ?_⟩
    intro b t _ μ ν _ _ _ _ Ξ m' P hp L hL hL' D
    exact False.elim (ex ⟨Ξ,m',P,hp,L,hL,hL',⟨D⟩⟩)

theorem grid_vanishing (ok : RootAux.Admissible α γ)
    (hH : horizon 1 γ ≤ H)
    (br : UpperInput.{u} α γ)
    (ito : Stops.{u} α γ)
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
                (Y t.v ω).toMeasure.real (Metric.ball (0:ℝ) (R/4))) / t.η))) ∂P := by
  obtain ⟨R,ε,c,e,hR,he,hc,h⟩ := grid_limit (C₀:=C₀) ok hH br ito pass cor
  refine ⟨R,ε,c,fun S r => e S (fixed r),hR,he,hc,?_⟩
  intro S hs r hr
  obtain ⟨hn,hl,hb⟩ := h S hs
  have hv := vanishing_limit hr
  exact ⟨fun i => hn _,hl.comp hv,hv.eventually hb⟩


end FixedGrid

end Link30
end DotIntegrals.Localized
end
