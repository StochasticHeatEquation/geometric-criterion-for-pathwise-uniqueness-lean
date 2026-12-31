import CMWhiteCost

/-! The lower estimate uses only the unedited density and order on
the box. The upper estimate uses exponent gamma*q after the shift. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace DotCM.Mix
open SHEUnified.Group11.Source (Z)
open DotCM.Gate (active active_bounds cutoff_estimate)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {s : ℝ≥0}
    {ξ γ q R M N m₀ : ℝ} {u v : Ω × Z → ℝ}

theorem charge_upper (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q)
    (mv : Measurable v) (hv : ∀ p, 0 ≤ v p) (ω : Ω)
    (iv : Integrable (fun z => v (ω,z) ^ (γ*q)) boxLaw) :
    (whiteCharge ξ γ mv ω univ).toReal ^ q ≤ powerMean v (γ*q) ω := by
  let t := (whiteCharge ξ γ mv ω univ).toReal
  have ht : 0 ≤ t := ENNReal.toReal_nonneg
  change t^q ≤ _
  rcases ht.eq_or_lt with he|ht
  · rw [← he,Real.zero_rpow (by linarith : q ≠ 0)]
    exact integral_nonneg (fun z => Real.rpow_nonneg (hv _) _)
  have ir := response_int hξ hg hg' hq mv hv ω iv
  have hi : Integrable (fun z => t + t^(1-q) * v (ω,z) ^ (γ*q)) boxLaw :=
    (integrable_const t).add (iv.const_mul _)
  have hle := integral_mono ir hi (fun z => response_cut hξ hg hg' (hv (ω,z)) ht hq)
  rw [integral_add (integrable_const t) (iv.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul] at hle
  change average (response v ξ γ) ω ≤ t + t^(1-q) * powerMean v (γ*q) ω at hle
  rw [charge_average hξ hg hg' mv hv ω] at hle
  have he : t^(1-q) * t^q = t := by rw [← Real.rpow_add ht,sub_add_cancel,Real.rpow_one]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < t^(1-q))
  rw [he]
  change 2*t ≤ _ at hle
  linarith only [hle]

theorem charge_lower (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q) (hr : 0 < R)
    (mv : Measurable v) (hv : ∀ p, 0 ≤ v p) (hu : ∀ p, 0 ≤ u p) (ω : Ω)
    (iu : Integrable (fun z => u (ω,z)) boxLaw)
    (iq : Integrable (fun z => u (ω,z)^q) boxLaw)
    (iv : Integrable (fun z => v (ω,z) ^ (γ*q)) boxLaw)
    (hord : ∀ᵐ z ∂boxLaw, u (ω,z) ≤ v (ω,z)) :
    average u ω ≤ (R^(1-γ)*ξ^γ + (2*R^(1-γ)) * (whiteCharge ξ γ mv ω univ).toReal)
      + R^(1-q)*powerMean u q ω := by
  have ir := response_int hξ hg hg' hq mv hv ω iv
  have ic := integrable_const (μ:=boxLaw) (R^(1-γ)*ξ^γ)
  have i1 : Integrable (fun z => R^(1-γ)*ξ^γ + R^(1-γ)*response v ξ γ (ω,z)) boxLaw :=
    ic.add (ir.const_mul (R^(1-γ)))
  have i2 : Integrable
      (fun z => R^(1-γ)*ξ^γ + R^(1-γ)*response v ξ γ (ω,z) + R^(1-q)*u (ω,z)^q)
      boxLaw := i1.add (iq.const_mul (R^(1-q)))
  have h : (fun z => u (ω,z)) ≤ᵐ[boxLaw]
      (fun z => R^(1-γ)*ξ^γ + R^(1-γ)*response v ξ γ (ω,z) + R^(1-q)*u (ω,z)^q) := by
    filter_upwards [hord] with z hz
    have hs : active ξ γ (u (ω,z)) ≤ response v ξ γ (ω,z) :=
      sub_le_sub (Real.rpow_le_rpow (add_nonneg (hu _) hξ) (add_le_add_left hz _) hg.le) le_rfl
    refine (cutoff_estimate hξ hg.le hg'.le hq hr (hu (ω,z))).trans ?_
    rw [mul_add,add_comm (_ * active ξ γ _)]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity))) le_rfl
  have hle := integral_mono_ae iu i2 h
  rw [integral_add i1 (iq.const_mul _),integral_add ic (ir.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul] at hle
  change average u ω ≤ R^(1-γ)*ξ^γ + R^(1-γ)*average (response v ξ γ) ω +
    R^(1-q)*powerMean u q ω at hle
  rw [charge_average hξ hg hg' mv hv ω] at hle
  linarith only [hle]

end DotCM.Mix
#check @DotCM.Mix.charge_upper
#print axioms DotCM.Mix.charge_upper
#check @DotCM.Mix.charge_lower
#print axioms DotCM.Mix.charge_lower
