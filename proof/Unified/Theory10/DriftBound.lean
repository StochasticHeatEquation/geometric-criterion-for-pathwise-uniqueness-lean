import Unified.Theory10.VectorSecond

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)

theorem lp_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf

theorem sub_sq {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x - y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  have h := ENNReal.ofReal_le_ofReal (show ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖),pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2])
  rw [ENNReal.ofReal_add (by positivity) (by positivity)] at h
  simpa only [
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm,ENNReal.ofReal_ofNat] using h

def driftFactor (a : Index) (M : ℝ) (T : ℝ≥0) (U : Set ℝ) :=
  ‖∫ z in Ioi M, z ∂marks a‖ₑ ^ 2 * (box T U univ ^ (1 / 2 : ℝ)) ^ 2

include hb in
theorem drift_fin (a : Index) (M : ℝ) (T : ℝ≥0) : driftFactor a M T U ≠ ∞ := by
  have h : IsFiniteMeasure (box T U) := finite_box hb T
  unfold driftFactor
  exact ENNReal.mul_ne_top (by finiteness)
    (ENNReal.pow_ne_top ((ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)).ne))

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (b : HilbertBasis ι ℝ E) {H : ℝ≥0 → Ω → ℝ → E} {K J : ℝ≥0 → Ω → E}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] m in
omit [CompleteSpace E] in
theorem drift_bound (a : Index) (M : ℝ) (hS : S ≤ T) {ω : Ω}
    (hf : MemLp (vecTest H ω) 2 (box S U)) :
    ‖vectorDrift a S U M H ω‖ₑ ^ 2 ≤ driftFactor a M T U * power S U H ω := by
  have hv : box S U univ ≤ box T U univ :=
    Measure.restrict_mono_set _ (show Ioc 0 S ×ˢ U ⊆ Ioc 0 T ×ˢ U from
      fun _ e => ⟨⟨e.1.1,e.1.2.trans hS⟩,e.2⟩) _
  have h1 : ‖∫ p, vecTest H ω p ∂box S U‖ₑ ≤
      eLpNorm (vecTest H ω) 2 (box S U) * (box T U univ) ^ (1 / 2 : ℝ) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_eNorm_le_eLpNorm_one.trans ?_)
    have hi := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
      (μ := box S U) (f := vecTest H ω) one_le_two zero_lt_one
    rw [ENNReal.toReal_one,ENNReal.toReal_ofNat,show (1:ℝ)/1-1/2=1/2 by norm_num] at hi
    exact hi.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hv (by norm_num)) _)
  unfold vectorDrift driftFactor power
  rw [eNorm_smul,mul_pow,← lp_sq hf.aestronglyMeasurable,mul_assoc,mul_comm (_ ^ (2:ℕ)) (eLpNorm _ _ _ ^ 2)]
  have hh := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow] at hh
  exact mul_le_mul_right hh _

end Unified.Theory10
