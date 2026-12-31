import DotL30Product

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


def Weighted (P : Fixed α → Measure E) (F : Fixed α → Reader E) : Prop :=
  ∀ b s, 0 < s → ∀ p : States, Along p.1 p.2 →
    ∀ B : Set ℝ, MeasurableSet B → ∀ W : State → ℝ, Measurable W →
    (∀ x, W x ∈ Icc (0:ℝ) 1) → (∀ x y, Along x y → W y ≤ W x) →
    (∫ w, W (states (F b) p s w).1 * amount B (states (F b) p s w) ∂P b) ≤
      (∫ x, heatOn s B x ∂gap p) * (∫ w, W (states (F b) p s w).1 ∂P b)

theorem assemble (ok : RootAux.Admissible α γ)
    (hH : horizon 1 γ ≤ H) (hC : 0 ≤ C₀)
    {c C : ℝ} (hc : 0 < c) (hC' : 0 < C) (bridge : Half.{u} α γ c C)
    (ito : LowerRoute.{u} α γ)
    (pass : Comparison.{u} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩) :
    ∃ d : Data, d.γ = γ ∧ d.H = H ∧ d.C = C₀ ∧
      ∀ (E : Type) [MeasurableSpace E] (P : Fixed α → Measure E) (F : Fixed α → Reader E),
        Readable.{u} γ P F → Weighted P F → Predecessors d P F := by
  have ha : 1 < α ∧ α ≤ 2 := ⟨ok.lower,ok.upper⟩
  have hg : 1/α ≤ γ ∧ γ < 1 := ⟨ok.power,ok.sub⟩
  obtain ⟨U,hU,lo⟩ := lower ha hg ((le_max_left 32 _).trans hH) hC ito
  obtain ⟨K,hK,hs,hconv⟩ := comparisons ha hg pass
  let d : Data := ⟨γ,ok.pos.le,ok.sub,H,C₀,hC,1,hH,U,hU.le,2*C,by positivity,
    coarseRate 1 c (powerIndex α γ) γ,coarseRate_pos 1 hc _ _,
    K,zero_le_one.trans hK,powerIndex α γ + 1/2⟩
  refine ⟨d,rfl,rfl,rfl,?_⟩
  intro E m P F hr hw
  exact ⟨hs E P F hr,hw,hconv E P F hr,lo E P F hr,upper ha hg hc hC' bridge hr⟩

end Link30
end DotIntegrals.Localized
end
