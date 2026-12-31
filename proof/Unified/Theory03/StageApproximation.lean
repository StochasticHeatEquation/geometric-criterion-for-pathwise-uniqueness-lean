import Unified.Theory03.StageLaws
import Actual.TerminalLaw
import StageKernel

open MeasureTheory Filter Set Unified Unified.Stable SheTheorem
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Slice
open CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Theory03.Terminal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {δ : Index} {a γ : ℝ} {k : ℕ} {T : ℝ≥0}

open SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight ProbabilityTheory
attribute [local instance] Slice.measure_borel Slice.measure_countable
local notation "FM" => FiniteMeasure ℝ

variable {K : Kernel FM FM} [IsMarkovKernel K]

/-- The remaining input for the stable branch is the marginal
identification of the power solutions. Starts include the zero measure. -/
theorem stable_approximation (δ : Index) (hg : 1/δ.val ≤ γ) (hg' : γ < 1) (hT : 0 < T)
    (identify : ∀ μ q, StableAt δ γ μ T q → q.toMeasure = K μ) :
    stageApproximation.{0} δ (fun _ => truncated δ) δ.val γ T K := by
  intro μ
  refine ⟨fun _ => Source δ,fun _ => inferInstance,fun _ => sourceLaw δ,
    fun _ => inferInstance,fun _ => sourceFiltration δ,fun _ => inferInstance,
    fun _ => madeDriver δ,fun n => n+2,fun _ => Nat.succ_pos _,
    stable_range δ hg hg',index_limit,?_⟩
  rw [stable_stage_laws (hg:=hg) (hg':=hg') (hT:=hT)]
  apply state_limit
  apply (stable_finite_terminal_law μ δ hg hg' hT).2
  exact fun q hq => ProbabilityMeasure.toMeasure_injective (identify μ q hq)

/-- The Gaussian terminal law uses the auxiliary PRM chosen by Actual,
with rate 2 k² and observed marks 1/k, not a limiting white noise. -/
theorem gaussian_approximation (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hT : 0 < T)
    (identify : ∀ μ q, GaussianAt γ μ T q → q.toMeasure = K μ) :
    stageApproximation.{0} auxiliaryIndex (fun _ => atomic auxiliaryIndex) 2 γ T K := by
  intro μ
  refine ⟨fun _ => Source auxiliaryIndex,fun _ => inferInstance,fun _ => sourceLaw auxiliaryIndex,
    fun _ => inferInstance,fun _ => sourceFiltration auxiliaryIndex,fun _ => inferInstance,
    fun _ => madeDriver auxiliaryIndex,fun n => n+2,fun _ => Nat.succ_pos _,
    white_range hg hg',index_limit,?_⟩
  rw [gaussian_stage_laws (hg:=hg) (hg':=hg') (hT:=hT)]
  apply state_limit
  apply (gaussian_finite_terminal_law μ hg hg' hT).2
  exact fun q hq => ProbabilityMeasure.toMeasure_injective (identify μ q hq)

#check stable_approximation
#print axioms stable_approximation
#check gaussian_approximation
#print axioms gaussian_approximation
end Unified.Theory03.Terminal
