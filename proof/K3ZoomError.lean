import K3ZoomTest
import K3StableTerminal
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem CriticalGeometry
open Unified.Theory12.HAP Unified.Theory06.Vague
open scoped NNReal ENNReal
namespace SHEUnified.K3.Zoom
variable {R C ε M γ : ℝ} {u v ψ φ f g : ℝ → ℝ}
theorem target_mass (hR : 0 < R) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {γ : ℝ} {f g : ℝ → ℝ}, γ < 1 → Continuous f →
    (∀ x, 0 ≤ f x) → Integrable g → 0 ≤ᵐ[volume] g → mass128 g ≤ M →
    Integrable (transform γ f g) ∧ (∫ x in Icc (-R) R, |transform γ f g x|) ≤ B := by
  have hc := continuous_heatKernel (by norm_num : (0:ℝ) < 128)
  obtain ⟨z,hz,low⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show -R ≤ R by linarith)) hc.continuousOn
  have p := heatKernel_pos (by norm_num : (0:ℝ) < 128) z
  refine ⟨|M| / heatKernel 128 z,by positivity,?_⟩
  intro γ f g hg cf nf ig ng hm
  have h := sub_pos.mpr hg
  have w : ∀ᵐ x ∂volume, 0 ≤ transform γ f g x ∧ transform γ f g x ≤ g x :=
    ng.mono fun x hx => absorb_le h (mul_nonneg h.le (nf x)) hx
  have iv : Integrable (transform γ f g) := by
    apply ig.mono
    · unfold transform absorb
      exact (((ig.aemeasurable.pow_const (1-γ)).sub
        (measurable_const.mul cf.measurable).aemeasurable).max
        aemeasurable_const |>.pow_const (1-γ)⁻¹).aestronglyMeasurable
    filter_upwards [w,ng] with x hx px
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1,abs_of_nonneg px]
    exact hx.2
  refine ⟨iv,(le_div_iff₀ p).mpr ?_⟩
  rw [mul_comm,← integral_const_mul]
  refine le_trans ?_ (hm.trans (le_abs_self M))
  unfold mass128
  refine le_trans ?_ (setIntegral_le_integral (mass_int ig)
    (ng.mono fun x hx => mul_nonneg (heatKernel_nonneg _ _) hx) (s:=Icc (-R) R))
  refine integral_mono_ae (iv.abs.integrableOn.const_mul _) (mass_int ig).integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae w] with x hx hw
  rw [abs_of_nonneg hw.1]
  exact mul_le_mul (low hx) hw.2 hw.1 (heatKernel_nonneg _ _)

theorem test_error (iu : Integrable u) (iv : Integrable v)
    (cφ : Continuous φ) (cψ : Continuous ψ)
    (out : ∀ x, x ∉ Icc (-R) R → ψ x = 0 ∧ φ x = 0)
    (bd : ∀ x, |φ x| ≤ C ∧ |φ x - ψ x| ≤ ε) :
    |(∫ x, φ x * u x) - ∫ x, ψ x * v x| ≤
      C * (∫ x in Icc (-R) R, |u x - v x|) + ε * (∫ x in Icc (-R) R, |v x|) := by
  have i₁ := iu.bdd_mul cφ.aestronglyMeasurable (ae_of_all _ fun x =>
    show ‖φ x‖ ≤ C by rw [Real.norm_eq_abs]; exact (bd x).1)
  have i₂ := iv.bdd_mul cψ.aestronglyMeasurable (ae_of_all _ fun x =>
    show ‖ψ x‖ ≤ C+ε by
      rw [Real.norm_eq_abs]
      linarith [(bd x).1,(bd x).2,abs_sub_abs_le_abs_sub (ψ x) (φ x),abs_sub_comm (ψ x) (φ x)])
  have diff : Integrable (fun x => u x - v x) := iu.sub iv
  rw [← integral_sub i₁ i₂,← integral_const_mul,← integral_const_mul,
    ← integral_add (diff.abs.integrableOn.const_mul _) (iv.abs.integrableOn.const_mul _)]
  let l := fun x => φ x * u x - ψ x * v x
  have e : (Icc (-R) R).indicator l = l := by
    ext x
    by_cases hx : x ∈ Icc (-R) R
    · exact indicator_of_mem hx _
    simp [indicator_of_notMem hx,l,(out x hx).1,(out x hx).2]
  change |∫ x, l x| ≤ _
  rw [← e,integral_indicator measurableSet_Icc]
  refine (abs_integral_le_integral_abs).trans (integral_mono (i₁.sub i₂).abs.integrableOn
    ((diff.abs.integrableOn.const_mul _).add (iv.abs.integrableOn.const_mul _)) ?_)
  intro x
  change |φ x * u x - ψ x * v x| ≤ C * |u x - v x| + ε * |v x|
  rw [show φ x*u x-ψ x*v x = φ x*(u x-v x)+(φ x-ψ x)*v x by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (bd x).1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (bd x).2 (abs_nonneg _))
#print axioms target_mass
#print axioms test_error
end SHEUnified.K3.Zoom