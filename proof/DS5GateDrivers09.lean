import DS5GateUniform09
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

abbrev later (F : Filtration ℝ≥0 m) (s : ℝ≥0) :=
  Unified.Shift.filtration (τ:=fun _ => s) (isStoppingTime_const F s)

abbrev clock (F : Filtration ℝ≥0 m) (s : ℝ≥0) (hr : 0 < r) :=
  Unified.Local17.Zoom.changed (later F s) hr

abbrev whiteAfter (W : WhiteNoise P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ) :
    WhiteNoise P (clock F s hr) :=
  noise (Unified.Shift.white W s) hr x

abbrev markedAfter (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ) :
    MarkedPRM i P (clock F s hr) :=
  Jump.scaledPRM (Unified.Shift.prm D s) hr x

theorem clock_eq (F : Filtration ℝ≥0 m) (s : ℝ≥0) (hr : 0 < r) (t : ℝ≥0) :
    clock F s hr t = F (s+r*t) := Unified.Shift.const F s (r*t)

theorem at_zero (F : Filtration ℝ≥0 m) (s : ℝ≥0) (hr : 0 < r) :
    clock F s hr 0 = F s := by rw [clock_eq,mul_zero,add_zero]

theorem at_one (p : Trial P F Q H a K A h) (hh : 0 < h) (hu : h ≤ 1) :
    clock F (p.t-h.toNNReal) (Real.toNNReal_pos.mpr hh) 1 = F p.t := by
  have ht : h.toNNReal ≤ p.t :=
    Real.toNNReal_le_iff_le_coe.mpr (by linarith [p.tx.1])
  rw [clock_eq,mul_one,tsub_add_cancel_of_le ht]

abbrev fullBox (s : ℝ≥0) (hr : 0 < r) (x : ℝ) (B : NoiseSet) :=
  Unified.Shift.box s (window hr x B)

theorem white_read (W : WhiteNoise P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (B : NoiseSet) (z : Ω) :
    (whiteAfter W s hr x).value B z =
      (r:ℝ)^(-(3:ℝ)/4) * W.value (fullBox s hr x B) z := rfl

theorem marked_read (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (z : Ω) {B : Set Stable.Point} (mb : MeasurableSet B) :
    (markedAfter D s hr x).N z B =
      D.N z (Unified.Shift.pushed s (Jump.rescale i r x ⁻¹' B)) := by
  change (Unified.Shift.shiftedMeasure D s z).map (Jump.rescale i r x) B = _
  rw [Measure.map_apply (Jump.rescale_meas i r x) mb,
    Unified.Shift.shiftedMeasure_eval D s z ((Jump.rescale_meas i r x) mb)]

theorem rect_eq (s : ℝ≥0) (hr : 0 < r) (x : ℝ) :
    fullBox s hr x DS5.Gauss.rect = DotCM.Mix.physical s r x := by
  have hp : 0 < (r:ℝ) := hr
  have hb := Real.sqrt_pos.mpr hp
  have eq : (fullBox s hr x DS5.Gauss.rect).carrier =
      (DotCM.Mix.physical s r x).carrier := by
    rw [DotCM.Mix.physical_image s hr x]
    have hn : DotCM.Mix.normalized = DS5.Gauss.rect.carrier := by
      change Icc (1/4:ℝ) (1/2) ×ˢ Icc (-1/4:ℝ) (1/4) =
        Icc (1/4:ℝ) (1/2) ×ˢ Icc (-(1/4):ℝ) (1/4)
      rw [neg_div]
    rw [hn]
    ext p
    constructor
    · rintro ⟨⟨u,v⟩,⟨hB,_⟩,rfl⟩
      refine ⟨(u/r,(v-x)/Real.sqrt r),hB,?_⟩
      apply Prod.ext
      · simp [DotCM.Mix.zoom,mul_div_cancel₀ _ hp.ne']
      simp [DotCM.Mix.zoom,mul_div_cancel₀ _ hb.ne']
    rintro ⟨⟨u,v⟩,hB,rfl⟩
    refine ⟨((r:ℝ)*u,x+Real.sqrt r*v),⟨?_,?_⟩,?_⟩
    · change coords r x ((r:ℝ)*u,x+Real.sqrt r*v) ∈ DS5.Gauss.rect.carrier
      simpa only [coords,Prod.map_apply,add_sub_cancel_left,mul_div_cancel_left₀ _ hp.ne',
        mul_div_cancel_left₀ _ hb.ne'] using hB
    · exact mul_pos hp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) hB.1.1)
    apply Prod.ext <;> simp [DotCM.Mix.zoom]
  generalize fullBox s hr x DS5.Gauss.rect = A at eq ⊢
  generalize DotCM.Mix.physical s r x = B at eq ⊢
  cases A
  cases B
  simp only at eq
  cases eq
  rfl

theorem physical_coordinate (p : Trial P F Q H a K A h) (W : WhiteNoise P F)
    (hh : 0 < h) (z : Ω) :
    (whiteAfter W (p.t-h.toNNReal) (Real.toNNReal_pos.mpr hh) p.x).value DS5.Gauss.rect z /
      Real.sqrt (volume.real DS5.Gauss.rect.carrier) = coordinate p (.white W) z := by
  rw [white_read,rect_eq,DS5.Gauss.rect_mass,← DotCM.Mix.normalized_volume]
  exact DotCM.Mix.physical_unit W _ (Real.toNNReal_pos.mpr hh) _ z

#print axioms clock_eq
#print axioms at_zero
#print axioms at_one
#print axioms white_read
#print axioms marked_read
#print axioms rect_eq
#print axioms physical_coordinate
end DS5.Gate09
