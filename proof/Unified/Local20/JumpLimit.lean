import Unified.Local20.JumpFinite
import Unified.Local20.JumpLayer
import Unified.TailProjected

/-! Pass from finite windows to the actual compensated integral. Only
the first moment of the clock root enters the convergence argument. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
open Unified.Stable Unified.BridgeScale
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
    {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
    {H : Ω → ℝ≥0 → ℝ → ℝ} {r T : ℝ≥0} {S : Set Point}
variable [F.IsComplete P]

theorem compensated_adapted (hi : Compensated D g I) : Adapted F I := by
  have hu := hi.isIntegral.unique (D.integral_spec hi.localCost hi.predictable)
  intro t B hB
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P)
    (D.integral_adapted hi.localCost hi.predictable t hB)
  filter_upwards [hu] with ω hw
  simp only [mem_preimage,hw t]

variable [F.IsRightContinuous]
variable (h : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ ↦ H p.1.2 p.1.1 p.2))
    (hi : Compensated D (markedSlice H r T S) I)
    (hc : (∫⁻ ω, amplitudeClock a H r T ω ^ (1/a.val) ∂P) < ∞)
include h hi hc

theorem jumpCut_L1 :
    Tendsto (fun n => ∫⁻ ω,
      ‖D.value (jumpCut a (markedSlice H r T S) n) T ω - I T ω‖ₑ ∂P) atTop (𝓝 0) := by
  let f := markedSlice H r T S
  have hu := canonical hi.predictable a
  have hm : Measurable (amplitudeClock a H r T) := by
    have hp : Tail.Pred F (fun s ω y => H ω s y) := h
    rw [show amplitudeClock a H r T = Tail.clock a.val r T (fun s ω y => H ω s y) from
      funext (amplitudeClock_eq a _ r T)]
    exact hp.clock a.val r T
  have hsub (n : ℕ) (t : ℝ) (ht : 0 < t) :
      P {ω | ENNReal.ofReal t < ‖D.value (jumpCut a f n) T ω - I T ω‖ₑ} ≤
        P {ω | ∃ s ≤ T, t < |D.value (jumpCut a f n) s ω - I s ω|} := by
    refine measure_mono fun ω hw => ⟨T, le_rfl, ?_⟩
    simpa only [mem_ofPred_eq,Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le] using hw
  refine jump_layer_limit a.property.1 (maximalConstant_finite a) hm hc ?_
    (fun n t ht => (hsub n t ht).trans (jumpCut_tail h hi n ht)) ?_
  · intro n
    exact (((D.value_adapted (hu.finite n) T).mono (F.le T) le_rfl).sub
      ((compensated_adapted hi T).mono (F.le T) le_rfl)).eNorm
  · intro t ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((D.canonical_iff f I).mpr hi.isIntegral T t ht) (fun _ => bot_le) (fun n => hsub n t ht)

theorem compensated_center {G : Set Ω} (hG : MeasurableSet[F 0] G) :
    Integrable (I T) P ∧ (∫ ω in G, I T ω ∂P) = 0 := by
  let f := markedSlice H r T S
  let X := fun n => D.value (jumpCut a f n) T
  have hw (n) : Integrable (X n) P ∧ (∫ ω in G, X n ω ∂P) = 0 :=
    window_center D ((canonical hi.predictable a).finite n) T hG
  have ht := jumpCut_L1 h hi hc
  have hI : Integrable (I T) P := by
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ∞ from ENNReal.zero_lt_top))).exists
    have hdiff : Integrable (X n - I T) P :=
      ⟨(hw n).1.aestronglyMeasurable.sub
        ((compensated_adapted hi T).mono (F.le T) le_rfl).aestronglyMeasurable, hn⟩
    simpa only [sub_sub_cancel] using (hw n).1.sub hdiff
  refine ⟨hI, ?_⟩
  suffices ‖∫ ω in G, I T ω ∂P‖ₑ ≤ 0 by simpa using this
  apply ge_of_tendsto ht
  apply Eventually.of_forall
  intro n
  have he : (∫ ω in G, X n ω - I T ω ∂P) = -(∫ ω in G, I T ω ∂P) := by
    rw [integral_sub (hw n).1.integrableOn hI.integrableOn,(hw n).2, zero_sub]
  rw [← eNorm_neg, ← he]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono' Measure.restrict_le_self le_rfl)

end Unified.Local20

#check Unified.Local20.compensated_center
#print axioms Unified.Local20.compensated_adapted
#print axioms Unified.Local20.jumpCut_L1
#print axioms Unified.Local20.compensated_center
