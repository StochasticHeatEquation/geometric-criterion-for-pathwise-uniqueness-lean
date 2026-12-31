import Dot03Bridge.All
import Unified.DotTakeover.OriginalJumpPaths05
import Unified.DotTakeover.Group13BackResult

/- Upgrade the unit input using the original deterministic-cut maximal theorem. -/
open MeasureTheory ProbabilityTheory Filter Topology Set SheTheorem
open Unified Unified.Local16 Unified.Local18.Backward
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {d : ClockRoot.Driver P F a} {b : Scheme a}
    {W : WhiteNoise P F} {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}

theorem unit_of_path (h : SchemePath d b γ μ X u) :
    UnitClock P F X μ a γ (Group13.Back.constant a γ) := by
  obtain ⟨H,hH⟩ := Group13.Back.backward_conditional_clock h 0
  have eq (r : ℝ≥0) (hr : r < 1) : Pinned.back X 1 0 r =ᵐ[P] H r := by
    filter_upwards [hH.version.agrees] with ω hω
    simpa only [Pinned.back,NNReal.coe_one,Group13.Back.start] using (hω r hr).symm
  refine ⟨H,hH.martingale,ae_of_all _ hH.version.cadlag,ae_of_all _ hH.version.left,
    eq,hH.version.initial,?_⟩
  intro r hr q hq hqa
  have bound := (hH.maximal q hq hqa).2.1 r hr
  unfold Group13.Back.AtCut at bound
  filter_upwards [eq r hr,bound] with ω hw hb
  rw [hw,← Real.eNorm_of_nonneg (hH.version.positive r ω)]
  exact hb

theorem finite_cost (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (q : ℝ) (_ : 1 < q) (_ : q < a) : Group13.Back.constant a γ q ≠ ∞ :=
  Group13.Back.cost_finite ha ha' hg hg' (Group13.Back.factor_finite a) q

theorem native_input (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1) :
    UnitInput.{v} a γ (Group13.Back.constant a γ) := by
  refine ⟨finite_cost ha ha' hg hg',?_⟩
  intro Ω m P pr F cp rc X u μ d b h
  exact unit_of_path (d := d) (b := b) (γ := γ) (u := u) (μ := μ) h

theorem bridge_descent_original {β : ℝ} (ha : 1 < a) (ha' : a ≤ 2)
    (hg : 1/a ≤ γ) (hg' : γ < 1) (hb : β ∈ Ioo (0:ℝ) 1) :
    AllBridges.{v} a γ β :=
  all_bridges (native_input.{v} ha ha' hg hg') hb

end Dot03Bridge
end
#check @Dot03Bridge.unit_of_path
#print axioms Dot03Bridge.unit_of_path
#check @Dot03Bridge.native_input
#print axioms Dot03Bridge.native_input
#check @Dot03Bridge.bridge_descent_original
#print axioms Dot03Bridge.bridge_descent_original
