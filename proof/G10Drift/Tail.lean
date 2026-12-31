import G10Drift.Heat

/-! Strict window for arbitrary fixed ratio, independently of the small-step restriction.
The pulled-back variance is exactly D, so no larger input moment is needed. -/
noncomputable section
open MeasureTheory Filter Set SheTheorem Unified
open ProbabilityTheory hiding moment
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12.Drift
namespace SHEUnified.Group10Drift
variable {K : Law} {k b s D l m C : ℝ}

def tailTest (D R : ℝ) (ν : FM) : ℝ :=
  ∫ y in {y : ℝ | R < |y|}, heatKernel D y ∂ν.toMeasure

theorem measurable_tailTest (hD : 0 < D) (R : ℝ) : Measurable (tailTest D R) := by
  let A := {y : ℝ | R < |y|}
  have mA : MeasurableSet A := measurableSet_lt measurable_const (continuous_abs.measurable : Measurable (fun y : ℝ => |y|))
  have mf := (continuous_heatKernel hD).measurable.indicator mA
  have m : Measurable (fun ν : FM => ν.toMeasure) := measurable_subtypeVal
  convert ((Measure.measurable_lintegral mf.ennreal_ofReal).comp m).ennreal_toReal using 1
  funext ν
  unfold tailTest
  rw [← integral_indicator mA]
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => indicator_nonneg (fun _ _ => heatKernel_nonneg _ _) _) mf.aestronglyMeasurable

theorem gaussian_exterior {E δ : ℝ} (hD : 0 < D) (lt : D < E) (hd : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R < |x| → heatKernel D x ≤ δ * heatKernel E x := by
  let A := (Real.sqrt (2*Real.pi*D))⁻¹
  let B := (Real.sqrt (2*Real.pi*E))⁻¹
  let c := (E-D)/(2*D*E)
  have hE := hD.trans lt
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  have pc : 0 < c := div_pos (sub_pos.mpr lt) (by positivity)
  let R := 1 + (A/(δ*B))/c
  have r : 1 ≤ R := by unfold R; exact le_add_of_nonneg_right (by positivity)
  refine ⟨R,zero_lt_one.trans_le r,fun x hx => ?_⟩
  have xx : R ≤ x^2 := by nlinarith [sq_abs x]
  have q : A/(δ*B) ≤ Real.exp (x^2*c) := by
    refine le_trans ((div_le_iff₀ pc).mp ?_) (le_trans
      (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
    unfold R at xx
    linarith
  have w : A * Real.exp (-(x^2*c)) ≤ δ*B := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm (δ*B)]
    exact (div_le_iff₀ (by positivity)).mp q
  have e : -x^2/(2*D) = -(x^2*c) + -x^2/(2*E) := by unfold c; field_simp; ring
  rw [heatKernel,ite_eq_left hD,heatKernel,ite_eq_left hE,e,
    Real.exp_add,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right w (Real.exp_pos _).le

theorem strict_tail (hK : KernelData K k) (hd : 1 < D) (hb : b ∈ Ioo (0:ℝ) 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ μ : FM, Integrable (tailTest D R) (full K k b μ) ∧
      0 ≤ act (full K k b) (tailTest D R) μ ∧
      act (full K k b) (tailTest D R) μ ≤ ε * moment μ D := by
  let E := 1 + (D-1)/b
  have hD := zero_lt_one.trans hd
  have bp := hb.1
  have h : D < E := by
    have : D-1 < (D-1)/b := (lt_div_iff₀ bp).mpr
      (mul_lt_of_lt_one_right (sub_pos.mpr hd) hb.2)
    unfold E
    linarith
  have e : 1 + (E-1)*b = D := by unfold E; rw [add_sub_cancel_left,div_mul_cancel₀ _ bp.ne']; ring
  let δ := ε/b^(-k)
  have p := Real.rpow_pos_of_pos bp (-k)
  have d : 0 < δ := div_pos he p
  obtain ⟨R₀,_,g⟩ := gaussian_exterior hD h d
  filter_upwards [eventually_ge_atTop R₀] with R hR
  intro μ
  obtain ⟨i,q⟩ := zoom_mean hK ⟨bp,hb.2.le⟩ (hD.trans h) μ
  rw [e] at q
  have n (ν : FM) : 0 ≤ tailTest D R ν := integral_nonneg fun _ => heatKernel_nonneg _ _
  have u (ν : FM) : tailTest D R ν ≤ δ * moment ν E := by
    unfold tailTest moment
    rw [← integral_const_mul]
    refine le_trans ?_ (setIntegral_le_integral (s := {y : ℝ | R < |y|}) ((moment_int ν (hD.trans h)).const_mul δ)
      (ae_of_all _ fun y => mul_nonneg d.le (heatKernel_nonneg E y)))
    exact integral_mono_ae (moment_int ν hD).integrableOn
      ((moment_int ν (hD.trans h)).const_mul δ).integrableOn
      ((ae_restrict_mem (measurableSet_lt measurable_const (continuous_abs.measurable : Measurable (fun y : ℝ => |y|)))).mono
        fun y hy => g y (hR.trans_lt hy))
  have j := (i.const_mul δ).mono_nonneg (measurable_tailTest hD R).aestronglyMeasurable
    (ae_of_all _ n) (ae_of_all _ u)
  refine ⟨j,integral_nonneg n,(integral_mono j (i.const_mul δ) u).trans_eq ?_⟩
  rw [integral_const_mul,q,← mul_assoc,div_mul_cancel₀ _ p.ne']

end SHEUnified.Group10Drift
end

#check SHEUnified.Group10Drift.tailTest
#print axioms SHEUnified.Group10Drift.tailTest
#check SHEUnified.Group10Drift.measurable_tailTest
#print axioms SHEUnified.Group10Drift.measurable_tailTest
#check SHEUnified.Group10Drift.gaussian_exterior
#print axioms SHEUnified.Group10Drift.gaussian_exterior
#check SHEUnified.Group10Drift.strict_tail
#print axioms SHEUnified.Group10Drift.strict_tail
