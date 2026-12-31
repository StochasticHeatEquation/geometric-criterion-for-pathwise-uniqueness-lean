import OB28LocalFocusBase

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

theorem focus_square (hT : 0 < T) (k : ℝ) (h : ν.toMeasure ≤ μ.toMeasure) :
    initSquare (focus T k 0 μ) (focus T k 0 ν) =
      ENNReal.ofReal (T:ℝ)⁻¹ * initSquare μ ν := by
  let c := ENNReal.ofReal ((T:ℝ)^(-k-1/2))
  let f := fun z : ℝ => (z-0)/Real.sqrt T
  let ρ := μ.toMeasure - ν.toMeasure
  have ht := NNReal.coe_pos.mpr hT
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hf : Measurable f := by unfold f; fun_prop
  have hm : Measurable squareCost := by unfold squareCost; fun_prop
  have he (z : ℝ) : squareCost (f z) = ENNReal.ofReal (T:ℝ)⁻¹ * squareCost z := by
    rw [squareCost,squareCost,← ENNReal.ofReal_mul (by positivity)]
    unfold f
    rw [sub_zero,div_pow,Real.sq_sqrt ht.le,div_eq_mul_inv,mul_comm]
  unfold initSquare
  rw [focus_split h, Measure.add_sub_cancel]
  change ((c • ρ.map f) Set.univ)⁻¹ * (∫⁻ y, squareCost y ∂(c • ρ.map f)) =
    ENNReal.ofReal (T:ℝ)⁻¹ * ((ρ Set.univ)⁻¹ * ∫⁻ y, squareCost y ∂ρ)
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,
    lintegral_smul_measure,smul_eq_mul,← ENNReal.div_eq_inv_mul,
    ENNReal.mul_div_mul_left _ _ hc ENNReal.ofReal_ne_top,lintegral_map hm hf,
    ENNReal.div_eq_inv_mul]
  simp_rw [he]
  rw [lintegral_const_mul _ hm,mul_left_comm]

theorem focus_square_bound (hT : 0 < T) (k : ℝ) (h : ν.toMeasure ≤ μ.toMeasure)
    (hf : initSquare μ ν ≠ ∞) (hb : (initSquare μ ν).toReal/(T:ℝ) ≤ C) :
    initSquare (focus T k 0 μ) (focus T k 0 ν) ≤ ENNReal.ofReal C := by
  have ht := NNReal.coe_pos.mpr hT
  rw [focus_square hT k h]
  have e : ENNReal.ofReal (T:ℝ)⁻¹ * initSquare μ ν =
      ENNReal.ofReal ((initSquare μ ν).toReal/(T:ℝ)) := by
    rw [div_eq_mul_inv,mul_comm (initSquare μ ν).toReal,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hf]
  exact e.trans_le (ENNReal.ofReal_le_ofReal hb)

end SHEUnified.DC30
end
#check SHEUnified.DC30.focus_square
#print axioms SHEUnified.DC30.focus_square
#check SHEUnified.DC30.focus_square_bound
#print axioms SHEUnified.DC30.focus_square_bound
