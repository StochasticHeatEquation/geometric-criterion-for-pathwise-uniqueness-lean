import OB28LocalFixed
import Dot03Bridge.Shift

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

def zoomFixed (b : Strong.Fixed α) (hT : 0 < T) (k : ℝ) : Strong.Fixed α :=
  ⟨(T:ℝ)^(-k)*b.ξ, mul_pos (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hT) _) b.pos,
    pre T 0 b.A,pre_interval T 0 b.interval,fun h => pre_bounded hT 0 (b.bounded h),
    fun h => by rw [b.full h]; exact Set.preimage_univ⟩

/-- One transformed filtration and one physical noise for both solutions. -/
theorem zoom_pair (hT : 0 < T)
    (x : SchemePath D b.scheme γ μ X u) (y : SchemePath D b.scheme γ ν Y v) :
    let k := powerIndex α γ
    let B := (zoomFixed b hT k).scheme
    ∃ L : ClockRoot.Driver P (changed F hT) α,
      SchemePath L B γ (focus T k 0 μ) (process T k 0 X) (field T k 0 u) ∧
      SchemePath L B γ (focus T k 0 ν) (process T k 0 Y) (field T k 0 v) := by
  cases D with
  | white W =>
    exact ⟨.white (noise W hT 0),Dot03Bridge.ScaleScheme.white (W := W) (b := b.scheme)
      (u := u) hT 0 x,Dot03Bridge.ScaleScheme.white (W := W) (b := b.scheme) (u := v) hT 0 y⟩
  | marked M =>
    exact ⟨.marked (scaledPRM M hT 0),Dot03Bridge.ScaleScheme.marked (D := M) (b := b.scheme)
      (u := u) hT 0 x,Dot03Bridge.ScaleScheme.marked (D := M) (b := b.scheme) (u := v) hT 0 y⟩

theorem focus_total (hT : 0 < T) (k : ℝ) (μ : FiniteMeasure ℝ) :
    ((focus T k 0 μ).mass : ℝ) = (μ.mass : ℝ)/(T:ℝ)^(k+1/2) := by
  have ht := NNReal.coe_pos.mpr hT
  have h (ν : FiniteMeasure ℝ) : (ν.mass : ℝ) = (ν.toMeasure Set.univ).toReal := by
    rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  rw [h,h]
  change (ENNReal.ofReal ((T:ℝ)^(-k-1/2)) *
    μ.toMeasure.map (fun z => (z-0)/Real.sqrt T) Set.univ).toReal = _
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),show -k-1/2 = -(k+1/2) by ring,
    Real.rpow_neg ht.le,div_eq_mul_inv]
  ring

theorem focus_gap (hT : 0 < T) (k : ℝ) (μ ν : FiniteMeasure ℝ) :
    pairGap (focus T k 0 μ) (focus T k 0 ν) = pairGap μ ν/(T:ℝ)^(k+1/2) := by
  rw [pairGap,focus_total hT,focus_total hT,← sub_div]
  rfl

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] m in
theorem focus_pay (hT : 0 < T) (k K : ℝ) (μ ν : FiniteMeasure ℝ)
    (X Y : Paths.Process Ω) (w : Ω) :
    gainPay K (pairGap (focus T k 0 μ) (focus T k 0 ν))
      (massDifference (process T k 0 X) (process T k 0 Y) w 2) =
    gainPay K (pairGap μ ν) (massDifference X Y w (T*2)) := by
  change gainPay K _ (pairGap (focus T k 0 (X (T*2) w)) (focus T k 0 (Y (T*2) w))) =
    gainPay K _ (pairGap (X (T*2) w) (Y (T*2) w))
  have ht := NNReal.coe_pos.mpr hT
  rw [focus_gap hT,focus_gap hT,gainPay,gainPay,
    div_div_div_cancel_right₀ (by positivity : (T:ℝ)^(k+1/2) ≠ 0)]

end SHEUnified.DC30
end
#check SHEUnified.DC30.zoom_pair
#print axioms SHEUnified.DC30.zoom_pair
#check SHEUnified.DC30.focus_total
#print axioms SHEUnified.DC30.focus_total
#check SHEUnified.DC30.focus_gap
#print axioms SHEUnified.DC30.focus_gap
#check SHEUnified.DC30.focus_pay
#print axioms SHEUnified.DC30.focus_pay
