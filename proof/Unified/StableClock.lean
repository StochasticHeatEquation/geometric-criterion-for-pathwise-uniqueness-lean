import Unified.PoissonAvoidance
import Unified.ClockTail
import Unified.GaussianCutoff
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Stable
open Unified.Clock
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {γ : ℝ}

theorem MarkedPRM.clock_of_void (D : MarkedPRM a P F)
    (hu : Paths.PredictableField F.predictable u) (hj : 0 ≤ a.val * γ)
    (T : ℝ≥0) {B : ℝ} (hB : 0 < B) :
    ∀ᵐ ω ∂P, D.N ω (fullJump T B γ u ω) = 0 →
      (∫⁻ p, power u (a.val*γ) ω p ∂spaceTime T) < ∞ := by
  let E := {p : Ω × Point | p.2 ∈ fullJump T B γ u p.1}
  have h : MarkedPredictable F (E.indicator (fun _ => (1:ℝ))) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
    have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.1.1) :=
      (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
    have hx : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.1) :=
      measurable_fst.comp measurable_snd
    have hv := hm.comp (measurable_fst.prodMk hx)
    have hs : MeasurableSet {p : (ℝ≥0 × Ω) × ℝ × ℝ | (p.1.2,p.1.1,p.2) ∈ E} :=
      (ht measurableSet_Ioc).inter (measurableSet_lt measurable_const
        (((NNReal.continuous_coe.measurable.comp hv).pow_const γ).mul
          (measurable_snd.comp measurable_snd)))
    exact Measurable.indicator measurable_const hs
  filter_upwards [D.finite_on_void h] with ω hw
  exact fun hn => finite_of_fullJump a hB hj hu ω T (hw hn)

def markField (γ : ℝ) (u : Paths.Field Ω) (f : ℝ → ℝ) (ω : Ω) (p : Point) : ℝ :=
  f p.2.1 * (u p.1 ω p.2.1 : ℝ)^γ * max p.2.2 0

theorem markField_measurable (hu : Paths.PredictableField F.predictable u)
    (γ : ℝ) {f : ℝ → ℝ} (hf : Measurable f) (ω : Ω) :
    Measurable (markField γ u f ω) := by
  have h : MarkedPredictable F (fun p => markField γ u f p.1 p.2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
    have hx : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => p.2.1) :=
      measurable_fst.comp measurable_snd
    have hv := hm.comp (measurable_fst.prodMk hx)
    exact ((hf.comp hx).mul ((NNReal.continuous_coe.measurable.comp hv).pow_const γ)).mul
      ((measurable_snd.comp measurable_snd).max measurable_const)
  exact h.measurable.comp (measurable_const.prodMk measurable_id)
end Unified.Stable
