import Unified.Group16Stop.LinearStopRestriction
import Unified.LipWhite
import Unified.TailInterface

/-! A concrete specialization for sqrt(2) W. Tail.Walsh already
incorporates the sqrt(2) factor in the definition of the integral. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.Group16Stop
open Unified.Conv Unified.Couple.Lip Unified.Theory10
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {D : Set ℝ}
    {b c u v : ScalarField Ω} {L C : ℝ} {σ : Ω → ℝ≥0}
    {μ : Start Ω} {R R' : Source Ω}

theorem InputL2.clock_two {G : Input Ω} (h : InputL2 P F T G) :
    ∀ᵐ ω ∂P, Tail.clock 2 0 T G ω ≠ ∞ := by
  filter_upwards [h.mem] with ω hm
  have hs := slice_meas h.pred ω
  have hf := (memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
    ENNReal.ofNat_ne_top hm.aestronglyMeasurable).mp hm
  rw [Clock.spaceTime, lintegral_prod _ (hs.eNorm.pow_const _).aemeasurable] at hf
  simpa only [Tail.clock, NNReal.coe_zero, ENNReal.toReal_ofNat, slice] using hf.ne

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

def white (W : WhiteNoise P F) (A : Heat) (T : ℝ≥0) (b u : ScalarField Ω) : Ω → Space :=
  Tail.walshMap Conv.basis W T (drive A T b u) T

theorem linear_stop_walsh (W : WhiteNoise P F) (A : Heat)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Mild P F T D A μ R c u (white W A T b u))
    (hv : Mild P F T D A μ R' c v (white W A T b v)) :
    Restricted P F T D σ A c u v (white W A T b (diffAt σ u v)) := by
  have hg := hu.1.drive_input A hb
  have hk := hv.1.drive_input A hb
  have hw := (hu.1.stopped hv.1 hs).drive_input A hb
  refine assemble A hc hs hR hu hv (rational_strip hT ?_)
  intro r _ x
  have e := Unified.Couple.white_before (t := r) hs
    (Tail.walshMap_spec Conv.basis W hg.pred hg.clock_two)
    (Tail.walshMap_spec Conv.basis W hk.pred hk.clock_two)
    (Tail.walshMap_spec Conv.basis W hw.pred hw.clock_two)
    (past r x) (drive_coord_stop A T b u v σ (past r x))
    (fun s ω y h => ⟨past_drive A x b u T r s ω y h, past_drive A x b v T r s ω y h⟩)
  exact e.mono fun ω h hr => h (WithTop.coe_le_coe.mpr hr)

end Unified.Group16Stop

#check Unified.Group16Stop.linear_stop_walsh
#print axioms Unified.Group16Stop.linear_stop_walsh
