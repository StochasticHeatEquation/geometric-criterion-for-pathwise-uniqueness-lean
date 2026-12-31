import Unified.Local18.SiteTest

/-! Price a single vacant interval in zoom coordinates. Its distance
is chosen before the test tolerance and before any initial measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

def feeAt (R d y : ℝ) : ℝ :=
  ∫ x in Ioo (d - 4*R) (d+1+4*R), heatKernel 1 (y-x)

theorem fee_constant {R d y B : ℝ} (hr : 0 < R)
    (h : ∀ x ∈ Ioo (d - 4*R) (d+1+4*R), heatKernel 1 (y-x) ≤ B) :
    feeAt R d y ≤ (1 + 8*R) * B := by
  refine (setIntegral_mono_on (integrable_heatKernel_sub zero_lt_one y).integrableOn
    (integrable_const B) measurableSet_Ioo h).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
    show d+1+4*R-(d-4*R) = 1+8*R by ring]

theorem fee_envelope {R ε : ℝ} (hr : 0 < R) (he : 0 < ε) :
    ∃ d B : ℝ, 0 < d ∧ 0 < B ∧ ∀ y : ℝ,
      feeAt R d y ≤ ε * heatKernel 128 y + B * (heatKernel 128 y - siteTest y) := by
  let p := heatKernel 128 2
  have hp : 0 < p := heatKernel_pos (by norm_num) _
  let r := Real.sqrt ((1 + 8*R) * 2 / (ε*p))
  have pr : 0 < r := by unfold r; positivity
  have er : r^2 = (1 + 8*R) * 2 / (ε*p) := Real.sq_sqrt (by positivity)
  let d := 2 + 4*R + r
  have pd : 0 < d := by unfold d; positivity
  let a := Real.sqrt 4 * Real.exp ((d+1+4*R)^2/2)
  have pa : 0 < a := by unfold a; positivity
  refine ⟨d,(1+8*R)*(a*Real.sqrt 128),pd,by positivity,?_⟩
  intro y
  rcases le_total |y| 2 with hy | hy
  · refine le_trans (b := (1+8*R) * (2/r^2)) (fee_constant hr ?_) ?_
    · intro x hx
      have e : r ≤ |y-x| := by
        have h : d - 4*R < x := hx.1
        unfold d at h
        linarith [(abs_le.mp hy).2, neg_le_abs (y-x)]
      simpa only [Real.sqrt_one, mul_one] using Regular.heat_away zero_lt_one pr e
    have e : (1 + 8*R) * (2/r^2) = ε*p := by
      rw [← mul_div_assoc, div_eq_iff (by positivity), er]
      field_simp
    rw [e]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (kernel_core (by norm_num) hy) he.le)
      (mul_nonneg (by positivity) (sub_nonneg.mpr (siteTest_bounds y).2))
  rw [siteTest_off hy, sub_zero, mul_assoc]
  refine le_add_of_nonneg_of_le (mul_nonneg he.le (heatKernel_nonneg _ _)) ?_
  apply fee_constant hr
  intro x hx
  have bound : |x| ≤ d+1+4*R := abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩
  rw [mul_assoc]
  exact (envelope_four bound y).trans
    (mul_le_mul_of_nonneg_left (narrow_kernel (by norm_num) le_rfl y) pa.le)

theorem fee_integral {R ε d B : ℝ}
    (bound : ∀ y, feeAt R d y ≤ ε * heatKernel 128 y + B * (heatKernel 128 y - siteTest y))
    (μ : FM) :
    (∫ y, feeAt R d y ∂(μ : Measure ℝ)) ≤
      ε * moment μ 128 + B * (moment μ 128 - siteValue μ) := by
  have i := kernel_integrable μ (by norm_num : (0:ℝ) < 128)
  have j := site_integrable μ
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun y => integral_nonneg fun x => heatKernel_nonneg 1 (y-x))
    ((i.const_mul ε).add ((i.sub j).const_mul B)) (ae_of_all _ bound)).trans_eq ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  have diff : Integrable (fun y => heatKernel 128 y - siteTest y) (μ : Measure ℝ) := i.sub j
  rw [integral_add (i.const_mul ε) (diff.const_mul B), integral_const_mul,
    integral_const_mul, integral_sub i j]
  rfl

theorem vacant_threshold {Q : Kernel FM FM} {A R M : ℝ}
    (surv : positiveSurvival Q A R) (ha : 0 ≤ A) (hr : 0 < R) (hm : 0 < M) :
    ∃ d δ : ℝ, 0 < d ∧ 0 < δ ∧ ∀ μ ∈ target M δ, (Q μ).real (occupied d) ≤ 1/4 := by
  let ε := (1/8 : ℝ) / ((1+A)*(M+1))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨d,B,hd,hb,h⟩ := fee_envelope hr he
  let δ := min 1 ((1/8 : ℝ)/((1+A)*B))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨d,δ,hd,hδ,?_⟩
  intro μ hμ
  obtain ⟨hl,hu⟩ : M < siteValue μ ∧ moment μ 128 < M+δ := hμ
  have nz : μ ≠ 0 := by
    rintro rfl
    simp [siteValue] at hl
    exact hm.not_ge hl.le
  refine (surv μ nz d (d+1) (by ring)).trans ?_
  refine (mul_le_mul_of_nonneg_left (fee_integral h μ) ha).trans ?_
  have u : moment μ 128 ≤ M+1 := by linarith [show δ ≤ 1 from min_le_left _ _]
  have v : moment μ 128 - siteValue μ ≤ δ := by linarith
  have g : ε * (M+1) + B * δ ≤ (1/4:ℝ)/(1+A) := by
    have t := (le_div_iff₀ (by positivity : 0 < (1+A)*B)).mp
      (show δ ≤ (1/8:ℝ)/((1+A)*B) from min_le_right _ _)
    have e : ε * ((1+A)*(M+1)) = 1/8 := div_mul_cancel₀ _ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine (mul_le_mul_of_nonneg_left ((add_le_add (mul_le_mul_of_nonneg_left u he.le)
    (mul_le_mul_of_nonneg_left v hb.le)).trans g) ha).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

end Unified.Local18
