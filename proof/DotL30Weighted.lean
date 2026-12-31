import DotL30Pair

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


variable {Ω : Type u} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {G : Filtration ℝ≥0 m} [G.IsComplete Q] [G.IsRightContinuous]

theorem weighted_of_input {D : ClockRoot.Driver Q G α} (cor : Correlation D γ)
    {P : Fixed α → Measure E} {F : Fixed α → Reader E}
    (mf : ∀ b, Measurable (F b))
    (ho : ∀ b x y, Along x y → ∀ᵐ z ∂P b, Dom (F b (x,z)).val (F b (y,z)).val)
    (input : Ω → E) (actual : ∀ (b : Fixed α) (μ : State),
      ∃ (Y : Paths.Process Ω) (y : Paths.Field Ω), SchemePath D b.scheme γ μ Y y ∧
        MeasurePreserving input Q (P b) ∧
        ∀ᵐ ω ∂Q, ∀ t, (F b (μ,input ω)).val t = Y t ω) :
    Weighted P F := by
  intro b s hs p h B hb W mw hw dw
  obtain ⟨Y,y,hy,hp,hY⟩ := actual b p.1
  obtain ⟨X,x,hx,_,hX⟩ := actual b p.2
  have ord : ∀ᵐ ω ∂Q, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure := by
    filter_upwards [hp.quasiMeasurePreserving.ae (ho b _ _ h),hY,hX] with ω hw hy' hx'
    intro t
    rw [←hy' t,←hx' t]
    exact hw t
  have sm := states_meas (mf b) p s
  have mm : Measurable (fun x : State => x.toMeasure) := measurable_subtypeVal
  have hv : Measurable (fun x : State => x.toMeasure.real B) :=
    ((Measure.measurable_coe hb).comp mm).ennreal_toReal
  have mg := (mw.comp sm.fst).mul ((hv.comp sm.snd).sub (hv.comp sm.fst))
  have transfer (ψ : E → ℝ) (mψ : Measurable ψ) :
      (∫ z, ψ z ∂P b) = ∫ ω, ψ (input ω) ∂Q := by
    rw [←hp.map_eq]
    exact integral_map hp.measurable.aemeasurable mψ.aestronglyMeasurable
  rw [transfer (fun z => W (states (F b) p s z).1 * amount B (states (F b) p s z)) mg,
    transfer (fun z => W (states (F b) p s z).1) (mw.comp sm.fst)]
  have eq : ∀ᵐ ω ∂Q, states (F b) p s (input ω) = (Y s ω,X s ω) := by
    filter_upwards [hY,hX] with ω hy' hx'
    exact Prod.ext (hy' s) (hx' s)
  have val : (∫ ω, W (states (F b) p s (input ω)).1 ∂Q) = ∫ ω, W (Y s ω) ∂Q := by
    apply integral_congr_ae
    filter_upwards [eq] with ω h'
    rw [h']
  rw [val]
  refine le_trans (le_of_eq ?_) (on_pair cor b h hx hy ord hs hb mw hw dw)
  apply integral_congr_ae
  filter_upwards [eq] with ω h'
  rw [h']

end Link30
end DotIntegrals.Localized
end
