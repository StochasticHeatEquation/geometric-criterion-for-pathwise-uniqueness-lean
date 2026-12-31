import Unified.Local20.WeightedClock

/-!
Local comparison, review 56. This is only the deterministic input step:
a multiplier supported in |z| ≤ N maps weighted L² into unweighted Lᵅ.
Use a positive minimum of the product of the weight and decay. This
reuses the full-slab Hölder estimate, including a = 2.
-/

open MeasureTheory Set Filter Real SheTheorem
open scoped ENNReal
noncomputable section
namespace Unified.Local20

theorem compact_min {N : ℝ} (hn : 0 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ × ℝ, p.1 ∈ Icc (0:ℝ) 1 → |p.2| ≤ N →
      c ≤ decay p * weight p := by
  let S := Icc (0:ℝ) 1 ×ˢ Icc (-N) N
  let f := fun p : ℝ × ℝ => decay p * weight p
  have cs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hs : S.Nonempty := ⟨(0,0), ⟨le_rfl, zero_le_one⟩, neg_nonpos.mpr hn, hn⟩
  have hc : ContinuousOn f S := by
    intro p hp
    have ht : 0 < 4 - 2*p.1 := by linarith [hp.1.2]
    have hw : ContinuousAt weight p := by
      have htime : Continuous (fun q : ℝ × ℝ => 4 - 2*q.1) := by fun_prop
      apply ContinuousAt.congr (f := fun q : ℝ × ℝ =>
        (√(2*π*(4-2*q.1)))⁻¹ * exp (-(q.2^2)/(2*(4-2*q.1))))
      · fun_prop (disch := positivity)
      · filter_upwards [(htime.continuousAt (x := p)).eventually
          (lt_mem_nhds ht)] with q hq
        simp only [weight, heatKernel, ite_eq_left hq]
    have hd : ContinuousAt decay p := by unfold decay; fun_prop (disch := positivity)
    exact (hd.mul hw).continuousWithinAt
  obtain ⟨p,hp,hm⟩ := cs.exists_isMinOn hs hc
  exact ⟨f p, mul_pos (decay_pos _) (weight_pos hp.1.2 _),
    fun q hq h => hm (show q ∈ S from ⟨hq,abs_le.mp h⟩)⟩

/-- Uniform in the input and multiplier. The constant is finite and
may depend on the truncation radius, unlike the main operator bound. -/
theorem truncated_input {a B N : ℝ} (ha : 1 < a) (ha' : a ≤ 2) (hB : 0 ≤ B) (hN : 0 ≤ N) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ b f : Field, AEStronglyMeasurable (weight • f) slab →
      (∀ᵐ p ∂slab, |b p| ≤ B ∧ (N < |p.2| → b p = 0)) →
      eLpNorm' (b * f) a slab ≤ C * eLpNorm' (weight • f) 2 slab := by
  obtain ⟨c,hc,hmin⟩ := compact_min hN
  refine ⟨‖B / c‖ₑ * holderCost a, ENNReal.mul_lt_top (by finiteness) (holderCost_finite ha),
    fun b f hf hb => ?_⟩
  have hp : 0 < a := zero_lt_one.trans ha
  calc
    _ ≤ eLpNorm' ((B/c) • (decay • (weight • f))) a slab := by
      refine eLpNorm'_mono_ae hp.le ?_
      filter_upwards [slab_time_ae,hb] with p ht h
      change ‖b p * f p‖ ≤ ‖B/c * (decay p * (weight p * f p))‖
      rcases le_or_gt |p.2| N with hn|hn
      · have hw : 0 < weight p := weight_pos ht.2 _
        have hm : |b p| ≤ B/c * (decay p * weight p) := by
          apply h.1.trans
          exact (div_mul_cancel₀ B hc.ne').symm.trans_le
            (mul_le_mul_of_nonneg_left (hmin p ht hn) (by positivity))
        rw [← mul_assoc (decay p), ← mul_assoc (B/c), norm_mul, norm_mul,
          Real.norm_of_nonneg (show 0 ≤ B/c * (decay p * weight p) from
            mul_nonneg (by positivity) (mul_nonneg (decay_pos p).le hw.le)), Real.norm_eq_abs (b p)]
        exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
      · rw [h.2 hn, zero_mul, norm_zero]
        exact norm_nonneg _
    _ = ‖B / c‖ₑ * eLpNorm' (decay • (weight • f)) a slab := eLpNorm'_const_smul _ hp
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right (decay_holder ha ha' hf) _

end Unified.Local20

#print axioms Unified.Local20.truncated_input
