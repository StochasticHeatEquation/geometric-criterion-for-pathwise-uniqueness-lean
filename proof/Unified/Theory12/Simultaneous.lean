import Unified.Theory12.GridStopRule
import Unified.Theory12.PastTime

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable [F.IsRightContinuous] [F.IsComplete P] {W : WhiteNoise P F}

theorem base_rule (W : WhiteNoise P F) : GridStopRule W := by
  intro H h hl τ ht hi
  obtain ⟨Y,hm,hy,hc⟩ := exists_continuous_integral_martingale W (h.stopField ht) hi
  have he (t) := (hy t).trans (integralProcess_ae W (h.stopField ht) hi t).symm
  refine ⟨Y,hm,hc,he,fun t => ?_⟩
  filter_upwards [Gaussian.localIntegral_agrees_stop W h hl ht hi t,he t] with ω hw hω
  exact fun hh => (hw hh).trans hω.symm

theorem simultaneous_stop (rule : GridStopRule W) {H : ℝ≥0 → Ω → ℝ → ℝ}
    (h : PredictableField F H) (hl : LocallySquareIntegrable P H)
    {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime F τ)
    (hi : MemLp (zeroExtendField (stopField τ H)) 2 (planeNoise P)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry Y) ∧
      (∀ t, Y t =ᵐ[P] integralUpTo W (h.stopField ht) hi t) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → localIntegral W h hl t ω = Y t ω := by
  obtain ⟨Y,hm,hc,he,ha⟩ := rule h hl ht hi
  refine ⟨Y,(continuous_pred hm.stronglyAdapted.adapted hc).mono
    (predictable_le_ambient F) le_rfl,he,?_⟩
  filter_upwards [ha 0,ae_all_iff.mpr (fun i => ha (denseSeq ℝ≥0 i))] with ω hz hw
  intro t hh
  by_cases h0 : t = 0
  · exact h0.symm ▸ hz bot_le
  have hX := (localIntegral_spec W h hl).1.1 ω
  refine tendsto_nhds_unique ((hX.continuousAt.tendsto.comp (near_limit h0)).congr' ?_)
    ((hc ω).continuousAt.tendsto.comp (near_limit h0))
  exact Eventually.of_forall fun n => hw (nearIndex n t)
    ((WithTop.coe_le_coe.mpr (near_spec n h0).1.le).trans hh)

end Unified.Theory12
