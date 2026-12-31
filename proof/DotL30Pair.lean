import DotL30Assemble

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


open Unified.Local18 Unified.Local18.Focus
open Unified.Laplace30 (gapAt obs smooth HeatCorrelation actual_double_borel)
open Unified.Laplace30.Coarse (windowTest window_obs window_test)

theorem smooth_indicator (s : ℝ≥0) {B : Set ℝ} (hb : MeasurableSet B) (x : ℝ) :
    smooth s (windowTest B 1) x = heatOn s B x := by
  rw [Unified.Laplace30.smooth_original,heatOn,← integral_indicator hb]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ B
  · rw [windowTest,indicator_of_mem hy,indicator_of_mem hy,div_one,mul_one,← neg_sub x y,
      heatKernel_neg]
  · rw [windowTest,indicator_of_notMem hy,indicator_of_notMem hy,mul_zero]

theorem amount_eq {p : States} (h : Along p.1 p.2)
    {B : Set ℝ} (hb : MeasurableSet B) :
    amount B p = obs (windowTest B 1) (variationState p.2 p.1) := by
  let ν : State := ⟨gap p, inferInstance⟩
  have e : variationState p.2 p.1 = ν := variation_of_sum (gap_add h).symm
  rw [window_obs hb,div_one,e,← gap_mass h]
  rfl

variable {Ω : Type u} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {G : Filtration ℝ≥0 m} [G.IsComplete Q] [G.IsRightContinuous]

/-- Only continuous decreasing weights and nonnegative bounded continuous
spatial tests are assumed, on an actual ordered pair driven by D. -/
def Correlation (D : ClockRoot.Driver Q G α) (γ : ℝ) : Prop :=
  ∀ (b : Fixed α) (μ ν : State) (X Y : Paths.Process Ω) (x y : Paths.Field Ω),
    SchemePath D b.scheme γ (μ+ν) X x → SchemePath D b.scheme γ μ Y y →
    (∀ᵐ ω ∂Q, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure) →
    ∀ s : ℝ≥0, 0 < s → HeatCorrelation Q ν X Y s

theorem on_pair {D : ClockRoot.Driver Q G α} (cor : Correlation D γ)
    (b : Fixed α) {p : States} (h : Along p.1 p.2)
    {X Y : Paths.Process Ω} {x y : Paths.Field Ω}
    (hx : SchemePath D b.scheme γ p.2 X x) (hy : SchemePath D b.scheme γ p.1 Y y)
    (ord : ∀ᵐ ω ∂Q, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure)
    {s : ℝ≥0} (hs : 0 < s) {B : Set ℝ} (hb : MeasurableSet B)
    {W : State → ℝ} (mw : Measurable W) (hw : ∀ z, W z ∈ Icc (0:ℝ) 1)
    (dw : ∀ z w, Along z w → W w ≤ W z) :
    (∫ ω, W (Y s ω) * amount B (Y s ω,X s ω) ∂Q) ≤
      (∫ a, heatOn s B a ∂gap p) * (∫ ω, W (Y s ω) ∂Q) := by
  let ν : State := ⟨gap p, inferInstance⟩
  have e : p.1 + ν = p.2 := by
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_add,add_comm]
    exact gap_add h
  have hx' : SchemePath D b.scheme γ (p.1+ν) X x := by rw [e]; exact hx
  have hc := cor b p.1 ν X Y x y hx' hy ord s hs
  have h' := actual_double_borel (r:=ofFixed b) hx' hy ord hs hc
    (window_test hb zero_lt_one) mw (fun z => (hw z).1) (fun z => (hw z).2)
    (fun z w hw => dw w z hw)
  simp_rw [smooth_indicator s hb] at h'
  refine le_trans (le_of_eq ?_) h'
  apply integral_congr_ae
  filter_upwards [ord] with ω ho
  rw [mul_comm,amount_eq (p:=(Y s ω,X s ω)) (ho s) hb]
  rfl

end Link30
end DotIntegrals.Localized
end
