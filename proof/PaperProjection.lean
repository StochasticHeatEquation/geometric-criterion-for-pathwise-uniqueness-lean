import PotPair
open MeasureTheory Real Unified.Theory02
open Unified.Theory07 (gauss)
noncomputable section
namespace CertAnalytic
set_option maxHeartbeats 1200000

def GramValues (g k : ℝ → ℝ) (M : Gram) : Prop :=
  (∫ x, g x * g x) = M.xx ∧ (∫ x, g x * k x) = M.xy ∧ (∫ x, k x * k x) = M.yy

theorem grams :
    let k := fun t : ℝ => t^2*gauss t
    GramValues gauss k mass ∧ GramValues (deriv gauss) (deriv k) derivGram := by
  intro k
  have e : first.u = gauss := by funext x; change test 0 x = _; simp [test,gauss]
  have d : second.u = k := by funext x; change test 2 x = _; simp [test,gauss,k]
  have e' : first.v = deriv gauss := by rw [← e]; exact funext fun t => (first.diff t).deriv.symm
  have d' : second.v = deriv k := by rw [← d]; exact funext fun t => (second.diff t).deriv.symm
  have h : Entries mass first.U second.U := gaussianMass
  have h' : Entries derivGram first.V second.V := gaussianDerivative
  obtain ⟨a,b,c⟩ := h
  obtain ⟨a',b',c'⟩ := h'
  rw [prod_inner first.hu first.hu,e] at a
  rw [prod_inner first.hu second.hu,e,d] at b
  rw [prod_inner second.hu second.hu,d] at c
  rw [prod_inner first.hv first.hv,e'] at a'
  rw [prod_inner first.hv second.hv,e',d'] at b'
  rw [prod_inner second.hv second.hv,d'] at c'
  exact ⟨⟨a,b,c⟩,a',b',c'⟩

theorem centered (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : Integrable (fun t => t^2) μ) :
    let r := ∫ t, t ∂μ
    Integrable (fun t => (t-r)^2) μ ∧
      (∫ t, (t-r)^2 ∂μ) = (∫ t, t^2 ∂μ) - r^2 := by
  intro r
  have hi : Integrable (fun t => t) μ :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hm).integrable (by norm_num)
  have e : (fun t : ℝ => (t-r)^2) = fun t => t^2 - 2*r*t + r^2 := by funext t; ring
  rw [e]
  refine ⟨(hm.sub (hi.const_mul (2*r))).add (integrable_const _),?_⟩
  rw [integral_add (show Integrable (fun t => t^2-2*r*t) μ from hm.sub (hi.const_mul (2*r)))
    (integrable_const _),integral_sub hm (hi.const_mul (2*r)),integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  unfold r
  ring

theorem cert_projections {n : ℝ → ℝ} (hn : MemLp n 2 (volume : Measure ℝ))
    (hn0 : ∀ᵐ x ∂volume, 0 ≤ n x) (hi : Integrable n) (h1 : (∫ x, n x) = 1)
    (hm : Integrable (fun t => t^2*n t)) :
    let μ := volume.withDensity (fun x => ENNReal.ofReal (n x))
    let l : ℝ := 119/100
    let f := CertOrdinary.potential l μ
    let C := energy l μ
    let m₁ := ∫ t, t ∂μ
    let w := (∫ t, t^2 ∂μ) - m₁^2
    let k := fun t : ℝ => t^2*gauss t
    HOne f ∧ pair l f f = C ∧
    (∀ h, HOne h → (∫ t, h t ∂μ) = pair l h f ∧
      2*(∫ t, h t ∂μ) ≤ min ((∫ t, n t^2) + ∫ t, h t^2) (C + pair l h h)) ∧
    (∀ t, √(pair l (K l t) (K l t)) = 1) ∧
    GramValues gauss k mass ∧ GramValues (deriv gauss) (deriv k) derivGram ∧
    (∫ t, (t-m₁)^2 ∂μ) = w ∧
    ∀ R : ℝ, 0 < R → let z := (R^2+2*R/l)⁻¹
      (max 0 (1-z*w))^2 ≤ C*tailNorm l R z := by
  intro μ l f C m₁ w k
  have hl : 0 < l := by norm_num [l]
  haveI : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hn0,h1,ENNReal.ofReal_one]
  haveI : NullSingletonClass μ := by
    constructor
    intro t
    exact (withDensity_absolutelyContinuous _ _) (measure_singleton t)
  have hs : Integrable (fun t => t^2) μ := by
    unfold μ
    apply (integrable_withDensity_iff_integrable_smul₀' hi.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    apply hm.congr
    filter_upwards [hn0] with x hx
    rw [ENNReal.toReal_ofReal hx,smul_eq_mul,mul_comm]
  obtain ⟨hw,ew⟩ := centered μ hs
  refine ⟨pot_HOne hl μ,pot_norm hl μ,fun h hh =>
    ⟨(pot_pair hl μ hh).symm,both_estimates hl μ hh hn hn0 rfl⟩,
    fun t => (exponential_kernel_reproducing hl t).2.1,
    grams.1,grams.2,ew,?_⟩
  intro R hr z
  have H := parabolic_projection hl hr μ m₁ hw
  dsimp only at H
  rw [ew] at H
  exact H

#print GramValues
#print mass
#print derivGram
#print tailNorm
#check cert_projections
#print axioms cert_projections
end CertAnalytic
