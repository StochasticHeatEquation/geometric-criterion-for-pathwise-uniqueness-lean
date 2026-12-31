import DS5GateDrivers09
import DS5FinalMoments
import Unified.Local17.WhiteZoom
import Unified.Local17.JumpDriver
import Unified.MildWhiteShift

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified SheTheorem
open Unified.Local17.Zoom Unified.Stable
open SHEUnified.PairFive.Repair
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Gate09
set_option maxHeartbeats 2300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {r : ℝ≥0} {Q H a K A h : ℝ} {i : Stable.Index}

open Unified.Couple (whiteRect whiteCode WhiteIndex)
open DS5.Gauss (rect)
open DotCM.Mix (physical)

theorem scaled_gram (s : ℝ≥0) (hr : 0 < r) (x : ℝ) (B : NoiseSet) :
    factor r ^ 2 * volume.real ((fullBox s hr x B).carrier ∩ (physical s r x).carrier) =
      volume.real (B.carrier ∩ rect.carrier) := by
  rw [← rect_eq s hr x, fullBox,fullBox,Unified.Shift.box_gram,covariance hr x]

theorem physical_shift (W : WhiteNoise P F) (s : ℝ≥0) (hr : 0 < r)
    (x : ℝ) (z : Ω) (j : WhiteIndex) :
    let B := physical s r x
    let J := fullBox s hr x (whiteRect j)
    DS5.Mass.shiftedCode (whiteAfter W s hr x) z j =
      (r:ℝ)^(-(3:ℝ)/4) * (W.value J z +
        volume.real (J.carrier ∩ B.carrier) / Real.sqrt (volume.real B.carrier)) := by
  intro B J
  have hp : 0 < factor r := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hr) _
  have hv := scaled_gram s hr x rect
  rw [rect_eq s hr x,inter_self,inter_self] at hv
  have hs : Real.sqrt (volume.real rect.carrier) = factor r * Real.sqrt (volume.real B.carrier) := by
    rw [← hv,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
  have hB : 0 < Real.sqrt (volume.real B.carrier) :=
    Real.sqrt_pos.mpr (DotCM.Mix.physical_bounds s hr x).1
  change factor r * W.value J z +
    volume.real ((whiteRect j).carrier ∩ rect.carrier) / Real.sqrt (volume.real rect.carrier) =
    factor r * (W.value J z +
      volume.real (J.carrier ∩ B.carrier) / Real.sqrt (volume.real B.carrier))
  rw [hs,← scaled_gram s hr x (whiteRect j)]
  change factor r * W.value J z + factor r ^ 2 * volume.real (J.carrier ∩ B.carrier) /
      (factor r * Real.sqrt (volume.real B.carrier)) = _
  field_simp
  <;> ring

theorem trial_box (p : Trial P F Q H a K A h) (hh : 0 < h) (hu : h ≤ 1) :
    (physical (p.t-h.toNNReal) h.toNNReal p.x).carrier =
      DS5.Grid.box ((p.t:ℝ)-h) p.x h := by
  have ht : h.toNNReal ≤ p.t :=
    Real.toNNReal_le_iff_le_coe.mpr (by linarith [p.tx.1])
  simp only [physical,DS5.Grid.box,NNReal.coe_sub ht,Real.coe_toNNReal _ hh.le]

#print axioms scaled_gram
#print axioms physical_shift
#print axioms trial_box
end DS5.Gate09
