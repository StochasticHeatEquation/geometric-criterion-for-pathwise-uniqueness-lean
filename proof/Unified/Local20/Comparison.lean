import Unified.Local20.SameNoise

/-!
Conditional weighted comparison for given mild fields, with the two
actual stochastic integrals on one filtered space. A common initial
heat term S cancels exactly. This does not construct a fixed point or
assert its positivity (separate obligations in the source).
-/

open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20

variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a k : ℝ} {S : Ω → Hilbert} {U V b R : Ω → Field}
    {M N : ℝ≥0 → Ω → Hilbert}

def Mild (P : Measure Ω) (S : Ω → Hilbert) (M : ℝ≥0 → Ω → Hilbert) (U : Ω → Field) :=
  ∀ᵐ ω ∂P, (S ω + M 1 ω : Hilbert) =ᵐ[slab] weight • U ω

theorem mild_sub (hu : Mild P S M U) (hv : Mild P S N V) :
    ∀ᵐ ω ∂P, (M 1 - N 1) ω =ᵐ[slab] weight • (U - V) ω := by
  filter_upwards [hu,hv] with ω h1 h2
  have eq : (M 1 - N 1) ω = (S ω + M 1 ω) - (S ω + N 1 ω) := by
    simp [add_sub_add_left_eq_sub]
  rw [eq]
  filter_upwards [Lp.coeFn_sub (S ω + M 1 ω) (S ω + N 1 ω),h1,h2] with p hd hp hq
  rw [hd, Pi.sub_apply, hp, hq]
  exact (mul_sub (weight p) (U ω p) (V ω p)).symm

theorem mild_difference_finite (hu : Mild P S M U) (hv : Mild P S N V)
    (iu : FiniteWeighted P 2 U) (iv : FiniteWeighted P 2 V)
    (hm : Measurable (M 1)) (hn : Measurable (N 1)) :
    FiniteWeighted P 2 (U-V) := by
  have h := mild_sub hu hv
  have he : (fun ω => ‖(M 1 - N 1) ω‖) =ᵐ[P] normAt 2 (U-V) := by
    filter_upwards [h] with ω hw
    simpa only [toReal_eNorm, normAt, wNorm] using congrArg ENNReal.toReal (weighted_two_norm hw)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [iu.meas, iv.meas] with ω h1 h2 using h1.sub h2
  · filter_upwards [h] with ω hw
    rw [← weighted_two_norm hw]
    exact eNorm_ne_top
  · have hmeas : Measurable (fun ω => ‖(M 1 - N 1) ω‖) := (hm.sub hn).norm
    refine (iu.integrable.add iv.integrable).mono' (hmeas.aestronglyMeasurable.congr he) ?_
    filter_upwards [iu.meas,iv.meas,iu.finite,iv.finite] with ω h1 h2 hi hj
    have hh := eLpNorm'_add_le (μ := slab) (measurable_weight.smul h1).aestronglyMeasurable
      (measurable_weight.smul h2).neg.aestronglyMeasurable (by norm_num : (1:ℝ) ≤ 2)
    rw [eLpNorm'_neg] at hh
    have eq : weight • (U - V) ω = weight • U ω + -(weight • V ω) := by
      funext p
      exact (mul_sub (weight p) (U ω p) (V ω p)).trans (sub_eq_add_neg _ _)
    rw [Real.norm_of_nonneg (show 0 ≤ normAt 2 (U-V) ω from wNorm_nonneg _ _)]
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hi,hj⟩) hh
    rw [ENNReal.toReal_add hi hj, ← eq] at ht
    exact ht

private theorem compare [IsProbabilityMeasure P] (hG : G ≤ F 0)
    (ha : 1 < a) (ha' : a ≤ 2) (hb : Coefficient P (threshold a k) b)
    (hu : Mild P S M U) (hv : Mild P S N V)
    (iu : FiniteWeighted P 2 U) (iv : FiniteWeighted P 2 V) (hr : FiniteWeighted P a R)
    (hm : Adapted F M) (hn : Adapted F N)
    (hs : (∀ᵐ ω ∂P, Measurable ((forcing b U R - linearInput b V) ω)) →
      (∀ᵐ ω ∂P, Tail.clock a 0 1 (driver (forcing b U R - linearInput b V)) ω ≠ ∞) →
      Moment P (F 0) a k (forcing b U R - linearInput b V) (M 1 - N 1)) :
    ∀ᵐ ω ∂P, P[normAt 2 (U-V) | G] ω ≤ errorCost k * P[normAt a R | G] ω := by
  have hx := mild_difference_finite hu hv iu iv ((hm 1).mono (F.le _) le_rfl)
    ((hn 1).mono (F.le _) le_rfl)
  rw [forcing_sub] at hs
  have hc := forcing_clock_finite ha ha' (threshold_pos _ _).le hb hx hr
  have hmeas : ∀ᵐ ω ∂P, Measurable (forcing b (U-V) R ω) := by
    filter_upwards [hb.meas,hx.meas,hr.meas] with ω hp hq hR using (hp.mul hq).add hR
  exact conditional_absorb (hG.trans (F.le 0)) ha ha' hb hx hr
    ((hs hmeas hc).restrict hG) (mild_sub hu hv)

variable {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem walsh_comparison {W : WhiteNoise P F} (hG : G ≤ F 0)
    (hb : Coefficient P (threshold 2 (Tail.gaussConst 1)) b)
    (hu : Mild P S M U) (hv : Mild P S N V)
    (iu : FiniteWeighted P 2 U) (iv : FiniteWeighted P 2 V) (hr : FiniteWeighted P 2 R)
    (p : Tail.Pred F (readField (forcing b U R))) (q : Tail.Pred F (readField (linearInput b V)))
    (hM : Tail.Walsh W e (driver_pred p)
      (forcing_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iu hr) M)
    (hN : Tail.Walsh W e (driver_pred q)
      (linear_clock_finite (by norm_num) le_rfl (threshold_pos _ _).le hb iv) N) :
    ∀ᵐ ω ∂P, P[normAt 2 (U-V) | G] ω ≤
      errorCost (Tail.gaussConst 1) * P[normAt 2 R | G] ω :=
  compare hG (by norm_num) le_rfl hb hu hv iu iv hr hM.1 hN.1 (walsh_sub_moment p q hM hN)

theorem jump_comparison {α : Stable.Index} {D : Stable.MarkedPRM α P F} (hG : G ≤ F 0)
    (hb : Coefficient P (threshold α.val (stableCost α)) b)
    (hu : Mild P S M U) (hv : Mild P S N V)
    (iu : FiniteWeighted P 2 U) (iv : FiniteWeighted P 2 V) (hr : FiniteWeighted P α.val R)
    (p : Tail.Pred F (readField (forcing b U R))) (q : Tail.Pred F (readField (linearInput b V)))
    (hM : Tail.Jump e D (driver (forcing b U R)) 0 1 univ M)
    (hN : Tail.Jump e D (driver (linearInput b V)) 0 1 univ N) :
    ∀ᵐ ω ∂P, P[normAt 2 (U-V) | G] ω ≤
      errorCost (stableCost α) * P[normAt α.val R | G] ω := by
  have f := forcing_clock_finite α.property.1 α.property.2.le (threshold_pos _ _).le hb iu hr
  have g := linear_clock_finite α.property.1 α.property.2.le (threshold_pos _ _).le hb iv
  exact compare hG α.property.1 α.property.2.le hb hu hv iu iv hr hM.1 hN.1
    (jump_sub_moment p q f g hM hN)

end Unified.Local20

#print axioms Unified.Local20.walsh_comparison
#print axioms Unified.Local20.jump_comparison
