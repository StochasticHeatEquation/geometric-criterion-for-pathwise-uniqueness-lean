import Unified.Local20.WalshCenter

/-! First moment of the actual linear clock root, and the centered
Walsh identity for a linear solution tested by a Hilbert direction. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local20
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a B : ℝ} {b X : Ω → Field} {M : ℝ≥0 → Ω → Hilbert}

theorem linear_clock_mean (ha : 1 < a) (ha' : a ≤ 2) (hB : 0 ≤ B)
    (hb : Coefficient P B b) (hx : FiniteWeighted P 2 X) :
    (∫⁻ ω, Tail.clock a 0 1 (driver (linearInput b X)) ω ^ (1/a) ∂P) < ∞ := by
  have hz := zero_weighted P (zero_lt_one.trans ha)
  have h : ∀ᵐ ω ∂P, Tail.clock a 0 1 (driver (linearInput b X)) ω ^ (1/a) ≤
      ENNReal.ofReal (linearCost a * B * normAt 2 X ω) := by
    filter_upwards [hb.meas,hb.bound,hx.meas,hx.finite,hz.meas,hz.finite]
      with ω hm hh hm' hi hm0 hi0
    have hs : Measurable (linearInput b X ω) := hm.mul hm'
    rw [driver_clock hs]
    have hu := clock_mixed_real ha ha' hB (b := b ω) (f := X ω) (R := (0 : Ω → Field) ω)
      (hh.mono fun _ hp => (abs_of_nonneg hp.1).trans_le hp.2) (hm.mul hm') hm0 hi hi0
    have h0 : weight • (0 : Field) = 0 := by funext p; exact mul_zero (weight p)
    simpa only [Pi.zero_apply, add_zero, wNorm, h0, eLpNorm'_zero (zero_lt_one.trans ha),
      ENNReal.toReal_zero, mul_zero, linearInput, normAt] using hu
  refine (lintegral_mono_ae h).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hx.integrable.const_mul (linearCost a * B))
    (ae_of_all _ fun _ => mul_nonneg (mul_nonneg (linearCost_nonneg a) hB) (wNorm_nonneg _ _))]
  exact ENNReal.ofReal_lt_top

variable {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {G : Set Ω}

theorem walsh_linear_center (hB : 0 ≤ B) (hb : Coefficient P B b)
    (hx : FiniteWeighted P 2 X) {p : Tail.Pred F (readField (linearInput b X))}
    (j : Tail.Walsh W e (driver_pred p)
      (linear_clock_finite (by norm_num) le_rfl hB hb hx) M)
    (hG : MeasurableSet[F 0] G) (x : Hilbert) :
    (∫ ω in G, ⟪x,M 1 ω⟫_ℝ ∂P) = 0 :=
  walsh_center j (linear_clock_mean (by norm_num) le_rfl hB hb hx) hG x

end Unified.Local20

#check Unified.Local20.walsh_linear_center
#print axioms Unified.Local20.linear_clock_mean
#print axioms Unified.Local20.walsh_linear_center
