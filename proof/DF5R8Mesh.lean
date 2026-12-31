import GridBanach
import LinearOrder

/-! Finite meshes on the prescribed noise for a bounded predictable
multiplier.  No spatial constancy of the multiplier is used. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {c : ℝ × Ω × ℝ → ℝ} {L : ℝ}

theorem l16_action_feedback (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (mc : Measurable c) (pc : PredictableField F (liftPlane c)) (bc : ∀ z, |c z| ≤ L) :
    Feedback P F 1 (L^2) (action c) := by
  refine ⟨fun p => action_pred pc p,fun p i => ?_,fun H => ?_,fun H V z => ?_⟩
  · rw [action_eq]
    exact act_mem mc bc p i
  · rw [action_eq]
    exact act_confined 1 c H
  · rw [action_eq,action_eq,Pi.mul_apply,Pi.mul_apply,← mul_sub,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr ((bc z).trans (le_abs_self L))) (sq_nonneg _)

theorem l16_emitted_pos {n : ℕ} {X : ℝ≥0 → Ω → sites n → ℝ}
    (hx : ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0), ∀ i, 0 ≤ X t ω i) :
    ∀ᵐ z ∂planeNoise P, 0 ≤ emitted X z := by
  have h₁ : ∀ᵐ p ∂P.prod (volume : Measure ℝ),
      ∀ t ≤ (1:ℝ≥0), ∀ i, 0 ≤ X t p.1 i :=
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae hx
  have h₂ : ∀ᵐ z ∂planeNoise P, ∀ t ≤ (1:ℝ≥0), ∀ i, 0 ≤ X t z.2.1 i :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))).ae h₁
  filter_upwards [h₂] with z hw
  rw [emitted,frame_value]
  split
  next hz =>
    have ht : z.1.toNNReal ≤ 1 :=
      Real.toNNReal_le_iff_le_coe.mpr (by simpa using hz.2.le)
    unfold cellField
    by_cases h : cell n z.2.2 ∈ sites n
    · let i : sites n := ⟨cell n z.2.2,h⟩
      rw [stair_inside (i:=i) (x:=z.2.2) rfl]
      exact hw _ ht i
    · simp only [stair_outside h,le_refl]
  next => exact le_rfl

variable [F.IsComplete P] [F.IsRightContinuous]

theorem l16_linear_grid (W : WhiteNoise P F) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {n : ℕ} (hn : 0 < n) (mc : Measurable c) (pc : PredictableField F (liftPlane c))
    (bc : ∀ z, |c z| ≤ L) (hl : 0 ≤ L) :
    ∃ Y : ℝ × Ω × ℝ → ℝ, Measurable Y ∧ confined 1 Y ∧
      MemLp (c * Y) 2 (planeNoise P) ∧ GridReads W μ 1 n c Y ∧
      (∀ᵐ z ∂planeNoise P, 0 ≤ Y z) := by
  have fb := l16_action_feedback P F mc pc bc
  obtain ⟨X,J,d,ix⟩ := solve_grid W μ hn zero_lt_one fb
  rw [action_eq] at d
  have q := d.toDriven.predict hn
  have mx : Measurable (emitted X) := (window_pred 1 q).measurable_zeroExtend
  have ib := act_mem mc bc q ix
  have nn := d.toDriven.nonneg hn pc bc hl ib EventuallyEq.rfl
  refine ⟨emitted X,mx,frame_confined 1 _,ib,?_,l16_emitted_pos nn⟩
  exact ae_of_all _ fun p hp =>
    d.toDriven.grid hn (mc.mul mx) (act_confined 1 c (cellField X)) hp

end Unified.Theory12.DC30

#check @Unified.Theory12.DC30.l16_action_feedback
#print axioms Unified.Theory12.DC30.l16_action_feedback
#check @Unified.Theory12.DC30.l16_emitted_pos
#print axioms Unified.Theory12.DC30.l16_emitted_pos
#check @Unified.Theory12.DC30.l16_linear_grid
#print axioms Unified.Theory12.DC30.l16_linear_grid
