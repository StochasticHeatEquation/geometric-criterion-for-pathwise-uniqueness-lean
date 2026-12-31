import Origin12
import Unified.Theory09.Coefficient
open MeasureTheory Set Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j : ℝ} {T : ℝ≥0} {D : PathData Ω}
set_option maxHeartbeats 1200000

theorem stop_eq (o : Ω) (h : Origin D X u a j T o) (hu : Unified.Paths.PredictableField F.predictable u)
    (hj : 0 ≤ j) (i : ℕ) (t : ℝ≥0) :
    shapeStop X u a j (i+1) T t o = (capped D i t o : WithTop ℝ≥0) := by
  have e := fun r => sublevel o h hu hj i t r
  cases hc : shapeStop X u a j (i+1) T t o with
  | top =>
    have g := (e (capped D i t o + 1)).mpr (by simp)
    simp [hc] at g
  | coe z =>
    have g : ∀ r, z < r ↔ capped D i t o < r := by
      intro r
      simpa only [hc,WithTop.coe_lt_coe] using e r
    exact congrArg (fun x : ℝ≥0 => (x : WithTop ℝ≥0))
      (le_antisymm (le_of_not_gt fun p => lt_irrefl z ((g z).mpr p))
        (le_of_not_gt fun p => lt_irrefl _ ((g _).mp p)))

theorem actual_stop {μ : Measure Ω} {α : ℝ} {ν : FiniteMeasure ℝ}
    [F.IsRightContinuous] [F.IsComplete μ]
    (path : Unified.Paths.PathData μ F α ν X u)
    (h : ∀ᵐ o ∂μ, Origin D X u a j T o) (ha : 0 < a) (hj : 0 ≤ j) (i : ℕ) (t : ℝ≥0) :
    IsStoppingTime F (fun o => (capped D i t o : WithTop ℝ≥0)) := by
  apply (shapeStop_time path ha j (i+1) T t).congr_ae (μ := μ)
  filter_upwards [h] with o ho
  exact (stop_eq o ho path.predictable hj i t).symm

theorem weight_eq (P : Gen.Par) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    P.weight h x = Unified.Theory09.weight h P.k x := by
  funext y
  unfold Gen.Par.weight Unified.Theory09.weight heatKernel φ
  rw [ite_eq_left hh, Real.rpow_neg hh.le,Real.rpow_add hh,← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),Real.rpow_neg hh.le]
  ring

theorem anchor_eq (ha : 0 < a) (ν : FiniteMeasure ℝ) :
    (∫ y, witnessHeat a y ∂(ν : Measure ℝ)) = anchor a ν := by
  unfold anchor
  congr 1
  funext y
  unfold witnessHeat heatKernel φ
  have h : 0 < a/2 := by positivity
  rw [ite_eq_left h,Real.rpow_neg h.le,← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),show 2*(a/2)=a by ring]
  ring
