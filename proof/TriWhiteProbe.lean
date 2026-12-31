import TriWhiteEnergy
import TriHeatMild

/-! Direct identification of scalar probes of the given Hilbert integral. -/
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

omit [IsProbabilityMeasure P] in
theorem probe_input (c f : ScalarField Ω) (n : ℕ) {p : Plane} (hp : p.1 < S) :
    (fun z => mean n p (fun q => lr S (factor c) f q z)) =ᵐ[planeNoise P]
      fun z => Real.sqrt 2 * zeroExtendField
        (timeWindow 0 S (coord (probe n p) (input S (c * f)))) z := by
  have hn : ∀ᵐ s : ℝ ∂volume, s ≠ (S:ℝ) := ae_iff.mpr (by simp)
  have hz : ∀ᵐ z ∂planeNoise P, z.1 ≠ (S:ℝ) :=
    (Measure.quasiMeasurePreserving_fst (ν := P.prod (volume : Measure ℝ))).ae hn
  filter_upwards [hz] with z heq
  simp only [mean,lr,integral_mul_const,← mul_assoc]
  by_cases ht : z.1 ∈ Ioo (0:ℝ) S
  · have hs : z.1.toNNReal ∈ Ioc (0:ℝ≥0) S :=
      ⟨Real.toNNReal_pos.mpr ht.1,Real.toNNReal_le_iff_le_coe.mpr ht.2.le⟩
    have he := probe_kernel n hp z.1.toNNReal z.2.2
    rw [mean,Real.coe_toNNReal _ ht.1.le] at he
    simp only [← he,frame_value,ite_eq_left ht,zeroExtendField,ite_eq_left ht.1.le,
      timeWindow,ite_eq_left hs,coord,input,drive,ite_eq_left hs.1,freeHeat,scalar,
      real_inner_smul_right,Pi.mul_apply,factor]
    ring
  · have h : z.1.toNNReal ∉ Ioc (0:ℝ≥0) S := fun h =>
      ht ⟨Real.toNNReal_pos.mp h.1,
        lt_of_le_of_ne (Real.toNNReal_le_iff_le_coe.mp h.2) heq⟩
    simp [frame_value,ht,zeroExtendField,timeWindow,h]

variable [F.IsRightContinuous] [F.IsComplete P]

theorem vector_meas (W : WhiteNoise P F) {G : Input Ω} (h : InputL2 P F S G) :
    Measurable ((LinearInputs16.WalshLine.integral W S).vector G S) := by
  have hh := LinearInputs16.WalshLine.clip h
  exact ((Tail.walshMap_spec Conv.basis W hh.pred hh.clock_two).1 S).mono (F.le _) le_rfl

theorem test_reads (W : WhiteNoise P F) {G : Input Ω} (h : InputL2 P F S G)
    (x : Conv.Space) {H : ℝ × Ω × ℝ → ℝ}
    (hm : MemLp H 2 (planeNoise P))
    (he : H =ᵐ[planeNoise P] fun z =>
      Real.sqrt 2 * zeroExtendField (timeWindow 0 S (coord x G)) z) :
    Reads W (fun ω => ⟪x,(LinearInputs16.WalshLine.integral W S).vector G S ω⟫_ℝ) H := by
  let J := timeWindow 0 S (coord x G)
  have hh : MemLp (zeroExtendField J) 2 (planeNoise P) := by
    refine (hm.const_mul (Real.sqrt 2)⁻¹).ae_eq ?_
    filter_upwards [he] with z hz
    rw [hz,inv_mul_cancel_left₀ (by positivity)]
  have hp := (h.coord_mem x).pred.timeWindow 0 S
  have hl := LinearInputs16.WalshLine.local_window (h.coord_mem x)
  have hr : LocalRead W S (localIntegral W hp hl S) (zeroExtendField J) :=
    ⟨_,hp,hl,EventuallyEq.rfl,EventuallyEq.rfl⟩
  have hc : causal S (zeroExtendField J) := by
    intro z hz
    simp [J,zeroExtendField,timeWindow,hz]
  have ht := LinearInputs16.WalshLine.test W h x
  rw [LinearInputs16.WalshLine.scalar_eq W (h.coord_mem x)] at ht
  exact reads_congr (reads_scale (Real.sqrt 2) (unclip_read hr hc hh)) ht he

end SHEUnified.TriHeat.White
end
#check @SHEUnified.TriHeat.White.probe_input
#print axioms SHEUnified.TriHeat.White.probe_input
#check @SHEUnified.TriHeat.White.vector_meas
#print axioms SHEUnified.TriHeat.White.vector_meas
#check @SHEUnified.TriHeat.White.test_reads
#print axioms SHEUnified.TriHeat.White.test_reads
