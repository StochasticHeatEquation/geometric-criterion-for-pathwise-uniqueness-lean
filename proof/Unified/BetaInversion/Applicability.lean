import Unified.BetaInversion.Resolvent
import Mathlib.MeasureTheory.Integral.Prod

namespace Unified.BetaInversion
open Set MeasureTheory Filter Function Polynomial
open scoped ENNReal NNReal Topology

noncomputable def positivePart (B : ℝ → ℝ) := (Ioi (0:ℝ)).piecewise B (fun _ => 0)
structure PositiveBoundedMeasurable (B : ℝ → ℝ) : Prop where
  measurable : Measurable (positivePart B)
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z > 0, ‖B z‖ ≤ M

theorem positivePart_eq {B : ℝ → ℝ} {z : ℝ} (hz : 0 < z) : positivePart B z = B z := by
  simp [positivePart,hz]

theorem positivePart_measurable {B : ℝ → ℝ} (hc : ContinuousOn B (Ioi 0)) :
    Measurable (positivePart B) :=
  hc.measurable_piecewise continuousOn_const measurableSet_Ioi

noncomputable def betaApply (a b : ℝ) (B : ℝ → ℝ) (z : ℝ) :=
  ∫ y in Ioo 0 1, betaKernel a b y * B (z/y)

theorem betaApply_integrable {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z)
    {B : ℝ → ℝ} (hB : PositiveBoundedMeasurable B) :
    IntegrableOn (fun y => betaKernel a b y * B (z/y)) (Ioo 0 1) := by
  obtain ⟨M,hM,hbound⟩ := hB.bound
  have hk : Measurable (betaKernel a b) := by unfold betaKernel; fun_prop
  have hmeas : Measurable (fun y => betaKernel a b y * positivePart B (z/y)) :=
    hk.mul (hB.measurable.comp (measurable_const.div measurable_id))
  have hi : IntegrableOn (fun y => betaKernel a b y * positivePart B (z/y)) (Ioo 0 1) := by
    apply ((betaKernel_integrable ha hb).mul_const M).mono' hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [norm_mul,Real.norm_of_nonneg (betaKernel_nonneg a b hy),positivePart_eq (div_pos hz hy.1)]
    exact mul_le_mul_of_nonneg_left (hbound (z/y) (div_pos hz hy.1)) (betaKernel_nonneg a b hy)
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [positivePart_eq (div_pos hz hy.1)]

theorem betaApply_positive_measurable {a b : ℝ} {B : ℝ → ℝ} (hB : PositiveBoundedMeasurable B) :
    Measurable (positivePart (betaApply a b B)) := by
  have hk : Measurable (betaKernel a b) := by unfold betaKernel; fun_prop
  have hmeas : Measurable (uncurry (fun z y => betaKernel a b y * positivePart B (z/y))) :=
    (hk.comp measurable_snd).mul (hB.measurable.comp (measurable_fst.div measurable_snd))
  have hm : Measurable (betaApply a b (positivePart B)) := by
    exact (hmeas.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioo (0:ℝ) 1))).measurable
  have heq : positivePart (betaApply a b B) = positivePart (betaApply a b (positivePart B)) := by
    ext z
    by_cases hz : 0 < z
    · rw [positivePart_eq hz,positivePart_eq hz]
      unfold betaApply
      apply setIntegral_congr_fun measurableSet_Ioo
      intro y hy
      dsimp only
      rw [positivePart_eq (div_pos hz hy.1)]
    · simp [positivePart,hz]
  rw [heq]
  exact hm.piecewise measurableSet_Ioi measurable_const

theorem betaApply_positive_bounded {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {B : ℝ → ℝ} (hB : PositiveBoundedMeasurable B) :
    PositiveBoundedMeasurable (betaApply a b B) := by
  refine ⟨betaApply_positive_measurable hB,?_⟩
  obtain ⟨M,hM,hbound⟩ := hB.bound
  refine ⟨(Real.Gamma a*Real.Gamma b/Real.Gamma (a+b))*M, by positivity,?_⟩
  intro z hz
  unfold betaApply
  calc
    _ ≤ ∫ y in Ioo 0 1, ‖betaKernel a b y * B (z/y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ioo 0 1, betaKernel a b y * M := by
      apply integral_mono_ae (betaApply_integrable ha hb hz hB).norm ((betaKernel_integrable ha hb).mul_const M)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [norm_mul,Real.norm_of_nonneg (betaKernel_nonneg a b hy)]
      exact mul_le_mul_of_nonneg_left (hbound (z/y) (div_pos hz hy.1)) (betaKernel_nonneg a b hy)
    _ = _ := by rw [integral_mul_const,betaKernel_integral ha hb]

theorem positiveBounded_const_mul {B : ℝ → ℝ} (hB : PositiveBoundedMeasurable B) (c : ℝ) :
    PositiveBoundedMeasurable (fun z => c*B z) := by
  refine ⟨?_,?_⟩
  · have heq : positivePart (fun z => c*B z) = fun z => c*positivePart B z := by
      ext z
      by_cases hz : 0 < z <;> simp [positivePart,hz]
    rw [heq]
    exact measurable_const.mul hB.measurable
  · obtain ⟨M,hM,hbound⟩ := hB.bound
    refine ⟨‖c‖*M,by positivity, fun z hz => ?_⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound z hz) (norm_nonneg _)

theorem T0_applies_bounded_measurable {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {B : ℝ → ℝ} (hB : PositiveBoundedMeasurable B) :
    (∀ z > 0, IntegrableOn (fun y => betaKernel p (1-p) y * B (z/y)) (Ioo 0 1)) ∧
       PositiveBoundedMeasurable (T0 p B) := by
  exact ⟨fun z hz => betaApply_integrable hp (sub_pos.mpr hp1) hz hB,
    positiveBounded_const_mul (betaApply_positive_bounded hp (sub_pos.mpr hp1) hB) _⟩

noncomputable def eulerInput (p : ℝ) (B : ℝ → ℝ) (z : ℝ) := p*B z-z*deriv B z

theorem eulerInput_bounded {p : ℝ} (hp : 0 < p) {B : ℝ → ℝ} (hB : BoundedEulerC1 B) :
    PositiveBoundedMeasurable (eulerInput p B) := by
  refine ⟨positivePart_measurable ((continuousOn_const.mul hB.continuous).sub
    (continuousOn_id.mul hB.derivative_continuous)),?_⟩
  obtain ⟨M,hM,hbound⟩ := hB.bounds
  refine ⟨(p+1)*M,by positivity,fun z hz => ?_⟩
  obtain ⟨h1,h2⟩ := hbound z hz
  calc
    _ ≤ ‖p*B z‖ + ‖z*deriv B z‖ := norm_sub_le _ _
    _ ≤ p*M + M := by rw [norm_mul,Real.norm_of_nonneg hp.le]; gcongr
    _ = _ := by ring

theorem S0_applies_boundedEulerC1 {p : ℝ} (hp : 0 < p)
    {B : ℝ → ℝ} (hB : BoundedEulerC1 B) :
    (∀ z > 0, IntegrableOn (fun y => (1-y)^(p-1) * (p*B (z/y)-(z/y)*deriv B (z/y))) (Ioo 0 1)) ∧
       PositiveBoundedMeasurable (S0 p B) := by
  have heq : (fun z y => betaKernel 1 p y * eulerInput p B (z/y)) =
      (fun z y => (1-y)^(p-1) * (p*B (z/y)-(z/y)*deriv B (z/y))) := by
    ext z y
    simp [betaKernel,eulerInput]
  constructor
  · intro z hz
    rw [← congrFun heq z]
    exact betaApply_integrable one_pos hp hz (eulerInput_bounded hp hB)
  · have h := positiveBounded_const_mul (betaApply_positive_bounded one_pos hp (eulerInput_bounded hp hB)) (Real.Gamma p)⁻¹
    have heq' : S0 p B = fun z => (Real.Gamma p)⁻¹ * betaApply 1 p (eulerInput p B) z := by
      ext z
      unfold S0 betaApply
      rw [congrFun heq z]
    rw [heq']
    exact h

theorem positiveBounded_congr {A B : ℝ → ℝ} (h : ∀ z > 0, A z = B z)
    (hA : PositiveBoundedMeasurable A) : PositiveBoundedMeasurable B := by
  refine ⟨?_,?_⟩
  · have heq : positivePart B = positivePart A := by
      ext z
      by_cases hz : 0 < z
      · rw [positivePart_eq hz,positivePart_eq hz,h z hz]
      · simp [positivePart,hz]
    rw [heq]
    exact hA.measurable
  · obtain ⟨M,hM,hbound⟩ := hA.bound
    exact ⟨M,hM,fun z hz => h z hz ▸ hbound z hz⟩

theorem omegaR_positiveBounded {p d Λ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d) (hΛ : 0 < Λ)
    (b : ℝ[X]) : PositiveBoundedMeasurable (omegaR p d Λ b) := by
  apply positiveBounded_congr (fun z hz => S0_omegaB hp hp1 hd hΛ hz b)
  exact positiveBounded_const_mul (S0_applies_boundedEulerC1 hp (omegaB_positiveBounded hΛ b)).2 (Real.Gamma p)

#print axioms T0_applies_bounded_measurable
#print axioms S0_applies_boundedEulerC1
#print axioms omegaR_positiveBounded
end Unified.BetaInversion
