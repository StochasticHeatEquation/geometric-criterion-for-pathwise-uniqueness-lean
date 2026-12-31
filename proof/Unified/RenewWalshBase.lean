import Unified.MildShift
import Unified.MildWalshRestart

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift

variable {Ω : Type*} [m : MeasurableSpace Ω]

def cell (D : SpatialCell) (_ : ℝ≥0) (_ : Ω) (x : ℝ) :=
  D.carrier.indicator (fun _ => (1:ℝ)) x

theorem hD (F : Filtration ℝ≥0 m) (D : SpatialCell) : PredictableField F (cell D) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact (measurable_const.indicator D.measurable).comp measurable_snd

theorem lD (P : Measure Ω) (D : SpatialCell) : LocallySquareIntegrable P (cell D) := by
  intro t
  filter_upwards with ω
  have he (s : ℝ) : spatialEnergy (cell D) ω s = volume D.carrier := by
    have he : (fun x => ‖cell D s.toNNReal ω x ^ 2‖ₑ) = D.carrier.indicator (fun _ => (1:ℝ≥0∞)) := by
      ext x
      by_cases h : x ∈ D.carrier <;> simp [cell,h]
    rw [spatialEnergy,he,lintegral_indicator D.measurable,setLIntegral_const,one_mul]
  simp_rw [pathEnergy,he]
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top D.finiteVolume (by simp)

variable {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
  [F.IsComplete P] [F.IsRightContinuous] {τ : Ω → ℝ≥0}

def RectShift (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (W : WhiteNoise P F) (V : WhiteNoise P (filtration hτ)) : Prop :=
  ∀ (D : SpatialCell) (s t : ℝ≥0), s ≤ t → ∀ᵐ ω ∂P,
    V.value (D.rectangle s t) ω = localIntegral W (hD F D) (lD P D) (τ ω + t) ω -
      localIntegral W (hD F D) (lD P D) (τ ω + s) ω

end Unified.Shift
