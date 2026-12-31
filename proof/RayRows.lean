import BallKernel

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Local20.DC30
open Past (Plane)
open Unified.Theory12 (planeNoise frame free_rows window_pred)
open Unified.Theory12.DC30 (lr)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → ℝ → ℝ} {C : ℝ × Ω × ℝ → ℝ}

theorem ray_rows (mc : Measurable C) (pv : PredictableField F V)
    (hi : MemLp (C * frame 1 V) 2 (planeNoise P)) :
    (∀ n p, MemLp (fun z => mean n p (fun q => lr 1 C V q z)) 2 (planeNoise P)) ∧
    ∀ᵐ p ∂volume, Tendsto
      (fun n => ∫ z, (mean n p (fun q => lr 1 C V q z) - lr 1 C V p z)^2 ∂planeNoise P)
        atTop (𝓝 0) := by
  let K (w : Plane × ℝ × Ω × ℝ) := lr 1 C V w.1 w.2
  have h := free_rows (T := 1) (μ := planeNoise P) (b := C * frame 1 V)
    (s := Prod.fst) (y := fun z => z.2.2) zero_lt_one measurable_fst measurable_snd.snd
    (mc.mul (window_pred 1 pv).measurable_zeroExtend) hi
  have hm := h.1.comp (show Measurable (@Prod.swap Plane (ℝ × Ω × ℝ)) from
    measurable_swap)
  have ho : MeasurePreserving Prod.swap (volume.prod (planeNoise P))
      ((planeNoise P).prod (volume : Measure Plane)) := Measure.measurePreserving_swap
  have hk := ho.integrable_comp_of_integrable h.2
  change Measurable K at hm
  change Integrable (fun w => K w ^ 2) (volume.prod (planeNoise P)) at hk
  exact mean_rows (K := K) (ν := planeNoise P) hm hk

end Unified.Local20.DC30
end
#check Unified.Local20.DC30.ray_rows
#print axioms Unified.Local20.DC30.ray_rows
