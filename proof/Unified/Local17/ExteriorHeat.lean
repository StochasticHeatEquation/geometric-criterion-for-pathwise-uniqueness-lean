import Unified.Local17.SurvivalSmoothing

/-! A second probe with width 256 controls the entire exterior of the
width-128 test. Its pulled-back width is at most 128 when b ≤ 1/16. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem heat_outside {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, x ∉ Icc (-R) R →
      heatKernel 128 x ≤ δ * heatKernel 256 x := by
  let A := (Real.sqrt (2*Real.pi*128))⁻¹
  let B := (Real.sqrt (2*Real.pi*256))⁻¹
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  let R := 1 + 512*(A/(δ*B))
  have r : 1 ≤ R := by unfold R; exact le_add_of_nonneg_right (by positivity)
  refine ⟨R,zero_lt_one.trans_le r,fun x hx => ?_⟩
  have xx : R ≤ x^2 := by
    have a : R < |x| := lt_of_not_ge fun q => hx (abs_le.mp q)
    nlinarith [sq_abs x]
  have q : A/(δ*B) ≤ Real.exp (x^2/512) := by
    unfold R at xx
    linarith [Real.add_one_le_exp (x^2/512)]
  have w : A * Real.exp (-(x^2/512)) ≤ δ*B := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm (δ*B)]
    exact (div_le_iff₀ (by positivity)).mp q
  rw [heatKernel,ite_eq_left (by norm_num : (0:ℝ)<128),heatKernel,
    ite_eq_left (by norm_num : (0:ℝ)<256),
    show -x^2/(2*128) = -(x^2/512)+ -x^2/(2*256) by ring,
    Real.exp_add,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right w (Real.exp_pos _).le

theorem exterior_gap {μ ν : FM} {R δ : ℝ} (h : (ν : Measure ℝ) ≤ (μ : Measure ℝ))
    (eq : (μ : Measure ℝ) (Icc (-R) R) = (ν : Measure ℝ) (Icc (-R) R))
    (kernel : ∀ x : ℝ, x ∉ Icc (-R) R → heatKernel 128 x ≤ δ * heatKernel 256 x) :
    gap μ ν ≤ δ * moment (variation μ ν) 256 := by
  have z : (variation μ ν : Measure ℝ) (Icc (-R) R) = 0 := by
    rw [← variation_add_of_order h,add_apply] at eq
    exact (ENNReal.add_left_inj (measure_ne_top _ _)).mp (eq.trans (zero_add _).symm)
  unfold gap moment
  rw [← integral_const_mul]
  apply integral_mono_ae (moment_int _ (by norm_num : (0:ℝ) < 128))
    ((moment_int _ (by norm_num : (0:ℝ)<256)).const_mul _)
  have ae : ∀ᵐ x ∂(variation μ ν : Measure ℝ), x ∉ Icc (-R) R := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using z
  filter_upwards [ae] with x hx
  exact kernel x hx

end Unified.Local17.Physical

#check Unified.Local17.Physical.heat_outside
#print axioms Unified.Local17.Physical.heat_outside
#check Unified.Local17.Physical.exterior_gap
#print axioms Unified.Local17.Physical.exterior_gap
