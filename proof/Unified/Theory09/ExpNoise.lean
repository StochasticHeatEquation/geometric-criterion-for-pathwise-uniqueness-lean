import Unified.Theory09.ExpProjection

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

open Laplace Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}


theorem exp_marks_rate (a : Index) {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    (∫⁻ z, ENNReal.ofReal (expError y (c * max z 0)) ∂marks a) =
      ENNReal.ofReal (Real.exp (-y)) * ENNReal.ofReal (stableRate a c) := by
  have hz : ∀ᵐ z ∂marks a, 0 < z := by
    rw [ae_iff,show {z : ℝ | ¬ 0 < z} = Iic 0 by ext; simp,marks_nonpositive]
  have hi : Integrable (fun z => psi (c*z)) (marks a) := (laplace_compensator a hc).1
  have he : ENNReal.ofReal (stableRate a c) = ∫⁻ z, ENNReal.ofReal (psi (c*z)) ∂marks a :=
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => psi_nonneg _)
  rw [he,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [hz] with z h
  rw [max_eq_left h.le,expError,ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem exp_noise (S : LocalSolution D γ μ X u) (R : ℕ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      noiseDrift (stableRate a) γ (fun s => X s ω) u ω R t =
        ENNReal.ofReal (∫ p in before t,
          expError (beforeMark X (test R) ω p) (markField γ u (test R) ω p) ∂intensity a) := by
  have hf : Gaussian.IsTest (test R) := test_smooth R
  have hj := mul_nonneg (zero_lt_one.trans a.property.1).le
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans S.admissible.1)
  filter_upwards [S.paths.cadlag,exp_removal S hf (test_nonneg R)] with ω hx hw t
  have hi := (hw t (intensity a) (by simp)).1
  have he := ofReal_integral_eq_lintegral_ofReal hi.integrable
    (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (psi_nonneg _))
  have hm : Measurable (fun p => ENNReal.ofReal
      (expError (beforeMark X (test R) ω p) (markField γ u (test R) ω p))) := by
    have hc : Continuous (Function.uncurry expError) := by unfold Function.uncurry expError psi; fun_prop
    exact (hc.measurable.comp ((beforeMark_meas hx hf).prodMk
      (markField_measurable S.paths.predictable γ hf.1.continuous.measurable ω))).ennreal_ofReal
  have hb : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (laplace R (Function.leftLim (fun s => X s ω) p.1.toNNReal)) *
      ENNReal.ofReal (stableRate a (test R p.2 * (u p.1.toNNReal ω p.2 : ℝ)^γ))) := by
    simp_rw [rate_power (stableRate_power a) hj]
    have hl : Continuous (laplace R) := ((pair_cont hf).neg).rexp
    exact ((measurable_left_read hx hl).comp measurable_fst).ennreal_ofReal.mul
      (((hf.1.continuous.measurable.comp measurable_snd).pow_const a.val).ennreal_ofReal.mul
        (measurable_power S.paths.predictable _ ω))
  have ht : before t =ᵐ[intensity a] Ioc 0 t ×ˢ univ := by
    filter_upwards [no_fixed_time a 0] with p hp
    have hpos : 0 < p.1 := lt_of_le_of_ne bot_le hp.symm
    simp [before,hpos]
  erw [he,Measure.restrict_congr_set ht,intensity,← Measure.restrict_prod_eq_prod_univ,
    lintegral_prod _ hm.aemeasurable,noiseDrift,spaceTime,lintegral_prod _ hb.aemeasurable,
    time_comap]
  apply lintegral_congr
  intro s
  erw [lintegral_prod _ (hm.comp measurable_prodMk_left).aemeasurable]
  apply lintegral_congr
  intro x
  simp only [Real.toNNReal_coe]
  exact (exp_marks_rate a (mul_nonneg (test_nonneg R x)
    (Real.rpow_nonneg (NNReal.coe_nonneg (u s ω x)) γ)) _).symm

end Unified.Theory09
