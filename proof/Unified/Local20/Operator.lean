import Unified.Local20.SameNoise

/-!
Weighted stochastic heat convolution from the original driver on the
unit strip. The event estimates give the particular case G = univ
without changing probability spaces. The input clock root has a
genuine finite value before conversion to a real number.
-/

open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H b X : Ω → Field} {a k : ℝ} {Y : Ω → Hilbert}

def inputNorm (a : ℝ) (H : Ω → Field) (ω : Ω) :=
  (eLpNorm' (decay • (weight • H ω)) a slab).toReal

structure Input (P : Measure Ω) (a : ℝ) (H : Ω → Field) : Prop where
  sections : ∀ᵐ ω ∂P, Measurable (H ω) ∧ eLpNorm' (decay • (weight • H ω)) a slab < ∞
  integrable : Integrable (inputNorm a H) P

private theorem transfer (hj : Moment P m₀ a k H Y) (hy : Measurable Y)
    {Z : Ω → ℝ} (hi : Integrable Z P) (hn : ∀ ω, 0 ≤ Z ω)
    (he : ∀ᵐ ω ∂P, eLpNorm' (emission (H ω)) a slab ≤ ENNReal.ofReal (Z ω)) :
    Integrable Y P ∧ ∀ G : Set Ω, MeasurableSet[m₀] G →
      (∫ ω in G, ‖Y ω‖ ∂P) ≤ noiseCost k * ∫ ω in G, Z ω ∂P := by
  have hc := (noiseCost_pos k).le
  have h (G : Set Ω) (hG : MeasurableSet[m₀] G) :
      (∫⁻ ω in G, ‖Y ω‖ₑ ∂P) ≤ ENNReal.ofReal (noiseCost k * ∫ ω in G, Z ω ∂P) := by
    rw [ENNReal.ofReal_mul hc, ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn)]
    exact (hj G hG).trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal ((le_abs_self k).trans (le_add_of_nonneg_left zero_le_one)))
      (lintegral_mono_ae (ae_restrict_of_ae he)))
  have hY : Integrable Y P := by
    have ht := (h univ MeasurableSet.univ).trans_lt ENNReal.ofReal_lt_top
    rw [Measure.restrict_univ] at ht
    exact ⟨hy.aestronglyMeasurable, ht⟩
  refine ⟨hY, fun G hG => ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_nonneg hn))).mp
  rw [ofReal_integral_norm_eq_lintegral_eNorm hY.integrableOn]
  exact h G hG

def KernelEstimate (P : Measure Ω) (m₀ : MeasurableSpace Ω) (a k : ℝ) (H : Ω → Field)
    (Y : Ω → Hilbert) : Prop :=
  Integrable Y P ∧ ∀ G : Set Ω, MeasurableSet[m₀] G →
    (∫ ω in G, ‖Y ω‖ ∂P) ≤ noiseCost k * rootCost * ∫ ω in G, inputNorm a H ω ∂P

theorem kernel_estimate (ha : 0 < a) (hi : Input P a H) (hj : Moment P m₀ a k H Y)
    (hy : Measurable Y) : KernelEstimate P m₀ a k H Y := by
  have hr := rootCost_pos.le
  have he : ∀ᵐ ω ∂P, eLpNorm' (emission (H ω)) a slab ≤
      ENNReal.ofReal (rootCost * inputNorm a H ω) := by
    filter_upwards [hi.sections] with ω hw
    apply (clock_decay ha _).trans_eq
    rw [ENNReal.ofReal_mul hr, inputNorm, ENNReal.ofReal_toReal hw.2.ne]
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  obtain ⟨hY,h⟩ := transfer hj hy (hi.integrable.const_mul rootCost)
    (fun _ => mul_nonneg hr ENNReal.toReal_nonneg) he
  refine ⟨hY, fun G hG => ?_⟩
  simpa only [integral_const_mul, mul_assoc] using h G hG

def Half (P : Measure Ω) (m₀ : MeasurableSpace Ω) (X : Ω → Field) (Y : Ω → Hilbert) : Prop :=
  Integrable Y P ∧ ∀ G : Set Ω, MeasurableSet[m₀] G →
    (∫ ω in G, ‖Y ω‖ ∂P) ≤ (1/2) * ∫ ω in G, normAt 2 X ω ∂P

theorem linear_half (ha : 1 < a) (ha' : a ≤ 2) (hb : Coefficient P (threshold a k) b)
    (hx : FiniteWeighted P 2 X) (hj : Moment P m₀ a k (linearInput b X) Y)
    (hy : Measurable Y) : Half P m₀ X Y := by
  have ht := (threshold_pos a k).le
  have hL := linearCost_nonneg a
  have hz := zero_weighted P (zero_lt_one.trans ha)
  have he : ∀ᵐ ω ∂P, eLpNorm' (emission (linearInput b X ω)) a slab ≤
      ENNReal.ofReal (linearCost a * threshold a k * normAt 2 X ω) := by
    filter_upwards [hb.meas,hb.bound,hx.meas,hx.finite,hz.meas,hz.finite]
      with ω hm hh hm' hi hm0 hi0
    have hu := clock_mixed_real ha ha' ht (b := b ω) (f := X ω) (R := (0 : Ω → Field) ω)
      (hh.mono fun _ hp => (abs_of_nonneg hp.1).trans_le hp.2) (hm.mul hm') hm0 hi hi0
    have h0 : weight • (0 : Field) = 0 := by funext p; exact mul_zero (weight p)
    simpa only [Pi.zero_apply, add_zero, wNorm, h0, eLpNorm'_zero (zero_lt_one.trans ha),
      ENNReal.toReal_zero, mul_zero, linearInput, normAt] using hu
  obtain ⟨hY,h⟩ := transfer hj hy (hx.integrable.const_mul (linearCost a * threshold a k))
    (fun _ => mul_nonneg (mul_nonneg hL ht) (wNorm_nonneg _ _)) he
  refine ⟨hY, fun G hG => (h G hG).trans ?_⟩
  rw [integral_const_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (threshold_le_half _ _) (integral_nonneg fun _ => wNorm_nonneg _ _)

variable {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem walsh_kernel (W : WhiteNoise P F) (p : Tail.Pred F (readField H)) (hi : Input P 2 H) :
    ∃ M, Tail.Walsh W e (driver_pred p) (driver_clock_finite (by norm_num) hi.sections) M ∧
      KernelEstimate P (F 0) 2 (Tail.gaussConst 1) H (M 1) := by
  obtain ⟨M,j⟩ := Tail.walsh_exists e W (driver_pred p)
    (driver_clock_finite (by norm_num) hi.sections)
  exact ⟨M,j,kernel_estimate (by norm_num) hi (walsh_moment j (hi.sections.mono fun _ h => h.1))
    ((j.1 1).mono (F.le _) le_rfl)⟩

theorem jump_kernel {α : Stable.Index} (D : Stable.MarkedPRM α P F)
    (p : Tail.Pred F (readField H)) (hi : Input P α.val H) :
    ∃ M, Tail.Jump e D (driver H) 0 1 univ M ∧
      KernelEstimate P (F 0) α.val (stableCost α) H (M 1) := by
  have hp := zero_lt_one.trans α.property.1
  obtain ⟨M,j⟩ := Tail.jump_exists e D (driver_pred p) MeasurableSet.univ
    (driver_clock_finite hp hi.sections)
  exact ⟨M,j,kernel_estimate hp hi (jump_moment j p (hi.sections.mono fun _ h => h.1))
    ((j.1 1).mono (F.le _) le_rfl)⟩

theorem walsh_half (W : WhiteNoise P F) (p : Tail.Pred F (readField (linearInput b X)))
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b) (hx : FiniteWeighted P 2 X) :
    ∃ M, Tail.Walsh W e (driver_pred p)
      (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb hx) M ∧
      Half P (F 0) X (M 1) := by
  obtain ⟨M,j⟩ := Tail.walsh_exists e W (driver_pred p)
    (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb hx)
  have hm : ∀ᵐ ω ∂P, Measurable (linearInput b X ω) := by
    filter_upwards [hb.meas,hx.meas] with ω hm hn using hm.mul hn
  exact ⟨M,j,linear_half (by norm_num) le_rfl hb hx (walsh_moment j hm)
    ((j.1 1).mono (F.le _) le_rfl)⟩

theorem jump_half {α : Stable.Index} (D : Stable.MarkedPRM α P F)
    (p : Tail.Pred F (readField (linearInput b X)))
    (hb : Coefficient P (threshold α.val (stableCost α)) b) (hx : FiniteWeighted P 2 X) :
    ∃ M, Tail.Jump e D (driver (linearInput b X)) 0 1 univ M ∧
      Half P (F 0) X (M 1) := by
  obtain ⟨M,j⟩ := Tail.jump_exists e D (driver_pred p) MeasurableSet.univ
    (linear_clock_finite α.property.1 α.property.2.le (threshold_pos _ _).le hb hx)
  have hm : ∀ᵐ ω ∂P, Measurable (linearInput b X ω) := by
    filter_upwards [hb.meas,hx.meas] with ω hm hn using hm.mul hn
  exact ⟨M,j,linear_half α.property.1 α.property.2.le hb hx (jump_moment j p hm)
    ((j.1 1).mono (F.le _) le_rfl)⟩

end Unified.Local20

#print axioms Unified.Local20.walsh_kernel
#print axioms Unified.Local20.jump_kernel
#print axioms Unified.Local20.walsh_half
#print axioms Unified.Local20.jump_half
