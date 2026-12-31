import Unified.Local20.JumpLimit
import K3Smoothed
import StableBack20
import Unified.Local16.RegBoundsTrue
import Unified.ResolvePoissonStop
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Stable Unified.Stable.Laplace SHEUnified.G20Desc.Back
open scoped NNReal ENNReal
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : Index}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
theorem jump_local (hi : Compensated D g I) :
    I 0 =ᵐ[P] (fun _ => 0) ∧
    ∃ σ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F σ P ∧
      ∀ n, Martingale (stoppedProcess I (σ n)) F P := by
  refine ⟨RegularizedBounds.jump_zero hi,_,costStop_localizes hi.predictable hi.localCost,?_⟩
  intro n
  let τ := costStop a g n
  have hs := costStop_stop hi.predictable a n
  let G := g - (later τ).indicator g
  let J := stoppedProcess I (fun w => (τ w : WithTop ℝ≥0))
  have hj : Compensated D G J := by
    have h := hi.sub (hi.after_stop hs)
    convert h using 1
    funext t w
    simp only [J,stoppedProcess,← WithTop.coe_min,Pi.sub_apply,sub_sub_cancel,τ]
    rw [min_comm t]; rfl
  have hb : (∫⁻ z, Unified.Stable.cost (G z) ∂P.prod (intensity a)) < ∞ := by
    have mk : Measurable (fun z => Unified.Stable.cost (G z)) := by
      unfold Unified.Stable.cost
      have hh := hj.predictable.measurable
      fun_prop
    rw [lintegral_prod _ mk.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono (g:=fun _ => (n:ℝ≥0∞)) ?_) ?_
    · intro w
      dsimp only [G]
      rw [before_stop τ g w Unified.Stable.cost cost_zero,lintegral_indicator (before_meas _)]
      exact costStop_bound a g n w
    simp
  apply (event_of_cost hj.predictable hb hj.isIntegral).martingale
  exact fun t => (Local20.compensated_adapted hj t).stronglyMeasurable
#print axioms jump_local
end SHEUnified.K3.Cut