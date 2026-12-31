import Unified.Local17.PhysicalAverage

/-! If the final narrow moment exceeds a on an event of probability p,
the intermediate law hits a two-sided box with probability at least p/2.
The estimate only uses the wide mean before, and the narrow mean after,
the intermediate time. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

theorem intermediate_hit {Q R : Kernel FM FM} {μ : FM} {a p D W M : ℝ}
    (hq : IsProbabilityMeasure (Q μ)) (hr : ∀ ν, IsProbabilityMeasure (R ν))
    (hc : IsProbabilityMeasure ((R ∘ₖ Q) μ))
    (ha : 0 < a) (hp : 0 < p) (hd : 0 < D) (hm : 0 < M)
    (size : (D/a + W) / M ≤ p/2)
    (hit : ENNReal.ofReal p ≤ (R ∘ₖ Q) μ {ν | a ≤ moment ν 1})
    (iy : Integrable (fun ν => moment ν 128) (Q μ))
    (wide : (∫ ν, moment ν 128 ∂Q μ) ≤ W)
    (narrow : ∀ ν, Integrable (fun ξ => moment ξ 1) (R ν) ∧
      (∫ ξ, moment ξ 1 ∂R ν) ≤ D * moment ν 1) :
    ENNReal.ofReal (p/2) ≤ Q μ (region M) := by
  let A := {ν : FM | a ≤ moment ν 1}
  have ma : MeasurableSet A := measurableSet_le measurable_const (moment_meas zero_lt_one)
  let f := A.indicator (1 : FM → ℝ)
  have int : Integrable f ((R ∘ₖ Q) μ) := (integrable_const (1:ℝ)).indicator ma
  have low : p ≤ ∫ ξ, f ξ ∂(R ∘ₖ Q) μ := by
    unfold f
    rw [integral_indicator_one ma]
    have h := ENNReal.toReal_mono (measure_ne_top _ _) hit
    rwa [ENNReal.toReal_ofReal hp.le] at h
  rw [Kernel.integral_comp int] at low
  let g := (region M).indicator (1 : FM → ℝ)
  have ig : Integrable g (Q μ) := (integrable_const (1:ℝ)).indicator (region_meas M)
  have iu : Integrable (fun ν => (D/a + moment ν 128)/M) (Q μ) :=
    ((integrable_const _).add iy).div_const _
  have est : p ≤ ∫ ν, g ν + (D/a + moment ν 128)/M ∂Q μ := by
    apply low.trans (integral_mono int.integral_comp (ig.add iu) ?_)
    intro ν
    let _ : IsProbabilityMeasure (R ν) := hr ν
    change (∫ ξ, f ξ ∂R ν) ≤ g ν + (D/a + moment ν 128)/M
    have yf : 0 ≤ moment ν 128 := integral_nonneg fun _ => heatKernel_nonneg _ _
    have bound : (∫ ξ, f ξ ∂R ν) ≤ 1 := by
      unfold f
      rw [integral_indicator_one ma]
      exact (measureReal_mono (μ := R ν) (subset_univ A)).trans_eq probReal_univ
    by_cases inside : ν ∈ region M
    · rw [show g ν = 1 from indicator_of_mem inside _]
      exact bound.trans (le_add_of_nonneg_right (by positivity))
    rw [show g ν = 0 from indicator_of_notMem inside _,zero_add]
    by_cases large : M ≤ moment ν 128
    · exact bound.trans ((one_le_div hm).mpr (large.trans
        (le_add_of_nonneg_left (by positivity))))
    have small : moment ν 1 ≤ M⁻¹ := le_of_not_ge fun h => inside ⟨h,(lt_of_not_ge large).le⟩
    obtain ⟨iz,z⟩ := narrow ν
    have il : a * (R ν).real A ≤ ∫ ξ in A, moment ξ 1 ∂R ν :=
      setIntegral_ge_of_const_le_real ma (measure_ne_top _ _) (fun _ h => h) iz.integrableOn
    have ub := il.trans ((setIntegral_le_integral iz
      (ae_of_all _ fun ξ => integral_nonneg fun _ => heatKernel_nonneg _ _)).trans z)
    unfold f
    rw [integral_indicator_one ma]
    refine ((le_div_iff₀' ha).mpr ub).trans ?_
    calc
      _ ≤ D * M⁻¹ / a := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left small hd.le) ha.le
      _ = D / a / M := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right yf) hm.le
  rw [integral_add ig iu,integral_div,integral_add (integrable_const _) iy,
    integral_const,probReal_univ,one_smul] at est
  unfold g at est
  rw [integral_indicator_one (region_meas M)] at est
  have upper := (div_le_div_of_nonneg_right (add_le_add le_rfl wide : D/a + _ ≤ D/a + W) hm.le).trans size
  exact (ENNReal.ofReal_le_ofReal (show p/2 ≤ (Q μ).real (region M) by linarith)).trans_eq
    (ofReal_measureReal (measure_ne_top _ _))

end Unified.Local17.Physical
