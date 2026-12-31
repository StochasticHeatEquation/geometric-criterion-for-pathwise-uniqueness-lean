import Unified.DotTakeover.G04Laplace.G04ComparisonAssembleR6
import Actual.ContinuousProfile
open MeasureTheory Set Filter Unified SheTheorem
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Paths.Process Ω} {u : Paths.Field Ω} {ν₀ : FiniteMeasure ℝ}
    [F.IsComplete P] [F.IsRightContinuous] {γ : ℝ}

theorem stable_actual_pathData {a : Stable.Index} {N : Stable.MarkedPRM a P F}
    (hx : Stable.LocalWeakSolution N γ ν₀ X u) :
    Paths.PathData P F a.val ν₀ X u := by
  refine ⟨hx.paths.adapted,hx.paths.initial,hx.paths.cadlag,hx.paths.gaussian,hx.paths.predictable,hx.paths.leftDensity,?_⟩
  intro T hT
  have h := stable_continuous hx hT
  refine ⟨fun ω x => continuousProfile ν₀ X hT x ω,?_,h.fixed⟩
  intro x
  have hm : Measurable (Function.uncurry (continuousProfile ν₀ X hT)) :=
    h.measurable.mono (MeasurableSpace.prod_mono le_rfl (F.le T)) le_rfl
  exact @Measurable.comp _ _ _ _ _ _ (Function.uncurry (continuousProfile ν₀ X hT))
    (fun ω : Ω => (x,ω)) hm measurable_prodMk_left

theorem gaussian_actual_pathData {N : WhiteNoise P F}
    (hx : Gaussian.WeakSolution N γ ν₀ X u) :
    Paths.PathData P F 2 ν₀ X u := by
  refine ⟨hx.paths.adapted,hx.paths.initial,hx.paths.cadlag,hx.paths.gaussian,hx.paths.predictable,hx.paths.leftDensity,?_⟩
  intro T hT
  have h := gaussian_continuous hx hT
  refine ⟨fun ω x => continuousProfile ν₀ X hT x ω,?_,h.fixed⟩
  intro x
  have hm : Measurable (Function.uncurry (continuousProfile ν₀ X hT)) :=
    h.measurable.mono (MeasurableSpace.prod_mono le_rfl (F.le T)) le_rfl
  exact @Measurable.comp _ _ _ _ _ _ (Function.uncurry (continuousProfile ν₀ X hT))
    (fun ω : Ω => (x,ω)) hm measurable_prodMk_left

end G04.Dual.Grid
#print axioms G04.Dual.Grid.stable_actual_pathData
#print axioms G04.Dual.Grid.gaussian_actual_pathData
