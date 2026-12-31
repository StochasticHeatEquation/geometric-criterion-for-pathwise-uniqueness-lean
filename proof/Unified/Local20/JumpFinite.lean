import Unified.TailStable

/-! The finite window is the literal compensated Poisson sum. The error of
clipping is controlled by the same stopped cost as the original marked slice. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
open Unified.Stable Unified.BridgeScale
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
    {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
    {H : Ω → ℝ≥0 → ℝ → ℝ} {r T : ℝ≥0} {S : Set Point}

theorem window_center (D : MarkedPRM a P F) (h : SimpleWindow a F g)
    (t : ℝ≥0) {G : Set Ω} (hG : MeasurableSet[F 0] G) :
    Integrable (D.value g t) P ∧ (∫ ω in G, D.value g t ω ∂P) = 0 := by
  have hm := D.process_martingale h.pred h.square
  refine ⟨(hm.integrable t).congr (D.value_ae h t).symm, ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae (D.value_ae h t)),
    ← hm.setIntegral_eq (show (0:ℝ≥0) ≤ t from bot_le) hG,
    integral_congr_ae (ae_restrict_of_ae (D.process_zero h.pred h.square))]
  simp

variable [F.IsComplete P] [F.IsRightContinuous]

theorem window_compensated (D : MarkedPRM a P F) (h : SimpleWindow a F g) :
    Compensated D g (D.value g) := by
  have hc : LocalCost a P g := by
    intro t
    apply ae_of_all
    intro ω
    let := h.finite ω
    rw [spent_eq]
    exact measure_lt_top _ _
  have hu : Approx a F g (fun _ => g) :=
    ⟨fun _ => h, fun _ _ => le_rfl, fun _ => tendsto_const_nhds⟩
  refine (compensated_iff h.pred).mpr ⟨hc, IsIntegral.of_approx ?_ hc h.pred hu⟩
  intro t ε hε
  simp [hε.not_gt]

abbrev jumpCut (a : Index) (g : Ω × Point → ℝ) := trunc (exhaustion a) Nat.cast g

omit m [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem jumpCut_error (a : Index) (g : Ω × Point → ℝ) (n : ℕ) (z : Ω × Point) :
    |jumpCut a g n z - g z| ≤ |g z| := by
  unfold jumpCut trunc
  by_cases hz : z.2 ∈ (exhaustion a n).carrier
  · rw [indicator_of_mem hz, Prod.mk.eta]
    have : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> grind [abs_eq_max_neg]
  · simp [hz]

theorem jumpCut_tail
    (h : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ ↦ H p.1.2 p.1.1 p.2))
    (hi : Compensated D (markedSlice H r T S) I)
    (n : ℕ) {ℓ : ℝ} (hl : 0 < ℓ) :
    P {ω | ∃ s ≤ T, ℓ < |D.value (jumpCut a (markedSlice H r T S) n) s ω - I s ω|} ≤
      maximalConstant a * ∫⁻ ω, min 1
        (amplitudeClock a H r T ω / ENNReal.ofReal (ℓ ^ a.val)) ∂P := by
  let f := markedSlice H r T S
  have he := (window_compensated D ((canonical hi.predictable a).finite n)).sub hi
  refine (IsIntegral.tail he.isIntegral he.predictable T hl).trans ?_
  unfold maximalConstant risk
  rw [mul_assoc,← lintegral_const_mul' _ _ (max_lt ENNReal.one_lt_top (C_lt_top a)).ne]
  apply mul_le_mul_right
  apply lintegral_mono
  intro ω
  dsimp only
  rw [mul_min_of_nonneg _ _ zero_le,mul_one]
  refine le_min ((min_le_left ..).trans (le_max_left ..))
    ((min_le_right ..).trans (le_trans ?_ ((spent_slice_le (a := a) h S r T ω hl).trans
      (mul_le_mul_left (le_max_right ..) _))))
  refine lintegral_mono fun p => ?_
  have hh : ‖(jumpCut a f n (ω,p) - f (ω,p)) / ℓ‖ₑ ≤ ‖f (ω,p) / ℓ‖ₑ := by
    simp only [Real.eNorm_eq_ofReal_abs, abs_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (jumpCut_error a f n _) (abs_nonneg _))
  exact min_le_min (pow_le_pow_left₀ zero_le hh 2) hh

end Unified.Local20

#check Unified.Local20.jumpCut_tail
#print axioms Unified.Local20.window_center
#print axioms Unified.Local20.window_compensated
#print axioms Unified.Local20.jumpCut_error
#print axioms Unified.Local20.jumpCut_tail
