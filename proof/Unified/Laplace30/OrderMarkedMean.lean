import Unified.Laplace30.OrderGapCompare

/-! Weighted coordinates of two actual ordered marked systems. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Matrix
namespace Unified.Laplace30.DualOrder.Gap
open Theory11 (clock State Model Forever heat)
open Theory12 (sites semigroup gen gen_test zeroOutside)
open Theory12.DC30 (sliceClock massOp gapBalance gapFlux heat_occ coord_mean marked_flux_sign)
set_option maxHeartbeats 480000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {δ : Stable.Index}
    {N : Stable.MarkedPRM δ P F} {D : Finset ℤ} {M : Model D} {a b : State D}
    {X Y : Ω → Theory11.Path D} {R : Ω → ℝ} {C : ℝ}

omit [IsProbabilityMeasure P] in
theorem bounded_factor {f : Ω → ℝ} (hf : Integrable f P) (hr : Measurable R)
    (hc : ∀ ω, ‖R ω‖ ≤ C) : Integrable (fun ω => f ω * R ω) P := by
  exact (hf.norm.mul_const C).mono'
    (hf.aestronglyMeasurable.mul hr.aestronglyMeasurable)
    (ae_of_all _ fun ω => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hc ω) (norm_nonneg _)))

def meanGap (P : Measure Ω) (X Y : Ω → Theory11.Path D) (R : Ω → ℝ)
    (s : ℝ≥0) (i : D) := ∫ ω, (X ω s i - Y ω s i) * R ω ∂P

theorem meanGap_int (hba : b ≤ a) (hb : 0 ≤ b)
    (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hy : Forever M N (fun _ => 0) (fun _ => b) Y)
    (hr : Measurable R) (hc : ∀ ω, ‖R ω‖ ≤ C) (s : ℝ≥0) (i : D) :
    Integrable (fun ω => (X ω s i - Y ω s i) * R ω) P :=
  bounded_factor ((coord_mean (hb.trans hba) hx i s).1.sub
    (coord_mean hb hy i s).1) hr hc

theorem meanGap_bdd (hba : b ≤ a) (hb : 0 ≤ b)
    (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hy : Forever M N (fun _ => 0) (fun _ => b) Y)
    (hr : Measurable R) (hc : ∀ ω, ‖R ω‖ ≤ C) (hC : 0 ≤ C) (s : ℝ≥0) (i : D) :
    |meanGap P X Y R s i| ≤ (∑ j, a j) * C := by
  obtain ⟨hi,hbnd⟩ := coord_mean (hb.trans hba) hx i s
  rw [meanGap,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h : ∀ᵐ ω ∂P, ‖(X ω s i - Y ω s i) * R ω‖ ≤ ‖X ω s i‖ * C := by
    filter_upwards [Theory11.forever_order (isStoppingTime_const F 0) hy hx] with ω hw
    obtain ⟨h₁,h₂⟩ := hw hba s bot_le
    have hy0 := h₂ hb i
    rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (h₁ i)),
      Real.norm_of_nonneg (hy0.trans (h₁ i))]
    exact mul_le_mul (sub_le_self _ hy0) (hc ω) (norm_nonneg _) (hy0.trans (h₁ i))
  refine (integral_mono_ae (meanGap_int hba hb hx hy hr hc s i).norm
    (hi.norm.mul_const C) h).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hbnd hC

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem meanGap_zero
    (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hy : Forever M N (fun _ => 0) (fun _ => b) Y) (R : Ω → ℝ) :
    meanGap P X Y R 0 = (∫ ω, R ω ∂P) • (a - b) := by
  funext i
  simp only [meanGap,(hx 0).start,(hy 0).start,integral_const_mul,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul]
  ring

theorem heat_matrix (M : Model D) (x : State D) (i : D) :
    heat M x i = (gen D M.l *ᵥ x) i := by
  rw [gen_test,heat,add_comm]
  rfl

theorem meanGap_drift (hba : b ≤ a) (hb : 0 ≤ b)
    (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hy : Forever M N (fun _ => 0) (fun _ => b) Y)
    (hr : Measurable R) (hc : ∀ ω, ‖R ω‖ ≤ C) (s : ℝ≥0) (i : D) :
    (∫ ω, gapFlux M X Y i ω s * R ω ∂P) = (gen D M.l *ᵥ meanGap P X Y R s) i := by
  simp only [gapFlux,heat_matrix,Matrix.mulVec,dotProduct,← Finset.sum_sub_distrib,
    ← mul_sub,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul,meanGap]
  · intro j _
    exact (meanGap_int hba hb hx hy hr hc s j).const_mul _

end Unified.Laplace30.DualOrder.Gap
