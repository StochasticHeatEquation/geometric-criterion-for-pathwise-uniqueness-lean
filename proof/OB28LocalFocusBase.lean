import OB28LocalZoomPair

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped NNReal ENNReal
namespace SHEUnified.DC30
universe v
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ k c C : ℝ} {J : ℕ}

open Unified.TerminalInterval
variable {X Y : Paths.Process Ω} {d K : ℝ} {s t : ℝ≥0}

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
    {f : Strong.Reader E} {R N : Ω → E} {D : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}

open Unified.Local17.Physical (focus powerIndex)
open Unified.Local17.Zoom (process changed field noise)
open Unified.Local17.Zoom.Jump (scaledPRM)
open Dot03Bridge.ScaleScheme (pre pre_bounded pre_interval zoom)
variable {T : ℝ≥0}

theorem base_evolve (ν : FiniteMeasure ℝ) {r : ℝ} (hr : 0 < r) :
    (baseHeat ν r).toReal = HeatStart.evolve ν r 0 := by
  unfold HeatStart.evolve
  simp only [zero_sub]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all ν.toMeasure fun y => heatKernel_nonneg r (-y))
    ((continuous_heatKernel hr).comp continuous_neg).aestronglyMeasurable).symm

theorem focus_base (hT : 0 < T) (k : ℝ) (ν : FiniteMeasure ℝ) :
    (baseHeat (focus T k 0 ν) 64).toReal =
      (T:ℝ)^(-k) * (baseHeat ν (64*(T:ℝ))).toReal := by
  have ht := NNReal.coe_pos.mpr hT
  rw [base_evolve _ (by norm_num),base_evolve _ (by positivity),← Dot03Bridge.zoom_eq T k 0,
    Dot03Bridge.zoom_evolve hT (by norm_num)]
  simp only [mul_zero,add_zero,mul_comm (T : ℝ) 64]

theorem focus_split (h : ν.toMeasure ≤ μ.toMeasure) (T : ℝ≥0) (k : ℝ) :
    (focus T k 0 μ).toMeasure =
      ENNReal.ofReal ((T:ℝ)^(-k-1/2)) •
        (μ.toMeasure-ν.toMeasure).map (fun z => (z-0)/Real.sqrt T) +
      (focus T k 0 ν).toMeasure := by
  let f := fun z : ℝ => (z-0)/Real.sqrt T
  let a := ENNReal.ofReal ((T:ℝ)^(-k-1/2))
  change a • μ.toMeasure.map f = a • (μ.toMeasure-ν.toMeasure).map f + a • ν.toMeasure.map f
  have hmf : Measurable f := by unfold f; fun_prop
  rw [← smul_add, ← Measure.map_add _ _ hmf, Measure.sub_add_cancel_of_le h]

theorem focus_le (h : ν.toMeasure ≤ μ.toMeasure) (T : ℝ≥0) (k : ℝ) :
    (focus T k 0 ν).toMeasure ≤ (focus T k 0 μ).toMeasure := by
  rw [focus_split h]
  intro A
  rw [Measure.add_apply]
  exact le_add_self

end SHEUnified.DC30
end
#check SHEUnified.DC30.base_evolve
#print axioms SHEUnified.DC30.base_evolve
#check SHEUnified.DC30.focus_base
#print axioms SHEUnified.DC30.focus_base
#check SHEUnified.DC30.focus_split
#print axioms SHEUnified.DC30.focus_split
#check SHEUnified.DC30.focus_le
#print axioms SHEUnified.DC30.focus_le
