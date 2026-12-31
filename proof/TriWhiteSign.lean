import TriWhiteProbe
import TriWhiteOutput
import TriHeatFinite

/-! White sign on each finite interval, on the original filtered space. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace Unified.Conv
namespace SHEUnified.TriHeat.White
open Unified
open Unified.Theory12
open Unified.Theory12.DC30
open Unified.Local20.DC30 (probe probe_eq mean patch patch_before probe_meas probe_limit mean_rows)
open Unified.Local20.Past (Plane)
set_option maxHeartbeats 1400000
open Unified.Group16Stop
open Unified.Couple.Lip (slice)
open Unified.LinearInputs16 (cost cost_lower)
open Unified.Theory10 (Multiplier freeHeat drive)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F}
    {c f : ScalarField Ω} {S : ℝ≥0} {η K : ℝ} {D : Set ℝ}
    {ν : FiniteMeasure ℝ}

variable [F.IsRightContinuous] [F.IsComplete P]

theorem line_reads (W : WhiteNoise P F) (hS : 0 < (S:ℝ))
    (hf : PredictableField F f) (hc : Measurable (factor c))
    (hi : MemLp (factor c * frame S f) 2 (planeNoise P))
    (hg : FieldL2 P F S (c * f))
    (hx : ∀ᵐ ω ∂P, slice f ω =ᵐ[Clock.spaceTime S]
      mildValue S ν 0 (c * f)
        ((LinearInputs16.WalshLine.integral W S).vector (input S (c * f))) ω) :
    LineReads W ν S (factor c) (frame S f) := by
  have h : InputL2 P F S (input S (c * f)) := hg.drive_input freeHeat (scalar_mul F 1)
  obtain ⟨hm,hl⟩ := ray_rows hS hc hf hi
  have hy := output hf (vector_meas W h) hx
  filter_upwards [hl,lr_sections hS hc hf hi,hy] with p hp hi' he
  intro ht
  exact reads_closed (fun n =>
    test_reads W h (probe n p) (hm n p) (probe_input c f n ht.1.2)) (he ht) hi' hp

/-- Signed bounded predictable multipliers are allowed. Neither compact support
nor a sign condition on the solution is needed for the lattice argument. -/
theorem sign (W : WhiteNoise P F) (hS : 0 < S) (hη : 0 < η)
    (hf : Weighted P F S η f) (hc : Multiplier F D c K)
    (hx : ∀ᵐ ω ∂P, slice f ω =ᵐ[Clock.spaceTime S]
      mildValue S ν 0 (c * f)
        ((LinearInputs16.WalshLine.integral W S).vector (input S (c * f))) ω) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime S, 0 ≤ slice f ω z := by
  have ht : 0 < (S:ℝ) := NNReal.coe_pos.mpr hS
  have mc := factor_meas hc.pred
  have bc := factor_bound hc
  have hi := act_mem mc bc hf.1 (frame_mem hf hη)
  have eqn := line_reads W ht hf.1 mc hi ((weighted_mul hf hc).field hη) hx
  exact slab_sign (tri_positive ht mc (factor_pred hc.pred) bc
    (mul_nonneg (Real.sqrt_nonneg _) hc.nonneg) hf.1 hi eqn)

end SHEUnified.TriHeat.White

namespace SHEUnified.TriHeat

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]

theorem whiteSign (W : WhiteNoise P F) : WhiteSign W := by
  intro k T _ hT ν c f K η hη hf hc _ hx
  exact White.sign W (by exact_mod_cast hT) hη hf hc hx

end SHEUnified.TriHeat
end
#check @SHEUnified.TriHeat.White.line_reads
#print axioms SHEUnified.TriHeat.White.line_reads
#check @SHEUnified.TriHeat.White.sign
#print axioms SHEUnified.TriHeat.White.sign
#check @SHEUnified.TriHeat.whiteSign
#print axioms SHEUnified.TriHeat.whiteSign
