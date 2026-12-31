import CMGaussianPrice

/-! Pointwise interpolation between the q-th ordinary cost and one
exponential moment. No estimate of the edited field is used. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace DotCM.Mix
open SHEUnified.Group11.Source (Z)
open DotCM.Gate (active active_bounds cutoff_estimate)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {s : ℝ≥0}
    {ξ γ q R M N m₀ : ℝ} {u v : Ω × Z → ℝ}

theorem likelihood_product {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x)
    (hg : 0 < γ) (hg' : γ < 1) : d*x^γ ≤ d^((1-γ)⁻¹)+x := by
  let D := d^((1-γ)⁻¹)
  have hD : 0 < D := by unfold D; positivity
  have he : D^(1-γ) = d := Real.rpow_inv_rpow hd.le (sub_pos.mpr hg').ne'
  have mul (z : ℝ) (hz : 0 < z) : z^(1-γ)*z^γ = z :=
    by rw [← Real.rpow_add hz,sub_add_cancel,Real.rpow_one]
  rcases le_total x D with h|h
  · have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h hg.le) hd.le
    have h2 := mul D hD
    rw [he] at h2
    exact (h1.trans_eq h2).trans (le_add_of_nonneg_right hx)
  · have hu := Real.rpow_le_rpow hD.le h (sub_pos.mpr hg').le
    rw [he] at hu
    exact ((mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ x^γ)).trans_eq
      (mul x (hD.trans_le h))).trans (le_add_of_nonneg_left hD.le)

theorem translated_cost {d : ℝ} (hd : 0 < d) (hg : 0 < γ) (hg' : γ < 1)
    (hu : ∀ p, 0 ≤ u p) (ω : Ω) (iq : Integrable (fun z => u (ω,z)^q) boxLaw) :
    d*powerMean u (γ*q) ω ≤ d^((1-γ)⁻¹) + powerMean u q ω := by
  by_cases hi : Integrable (fun z => u (ω,z)^(γ*q)) boxLaw
  · have ir : Integrable (fun z => d^((1-γ)⁻¹) + u (ω,z)^q) boxLaw :=
      (integrable_const _).add iq
    have hle := integral_mono (hi.const_mul d) ir (fun z => by
      rw [mul_comm γ q,Real.rpow_mul (hu (ω,z))]
      exact likelihood_product hd (Real.rpow_nonneg (hu (ω,z)) q) hg hg')
    rw [integral_const_mul,integral_add (integrable_const _) iq,integral_const,
      probReal_univ,one_smul] at hle
    exact hle
  · unfold powerMean average
    rw [integral_undef hi,mul_zero]
    exact add_nonneg (by positivity) (integral_nonneg fun z => Real.rpow_nonneg (hu _) _)

end DotCM.Mix
#check @DotCM.Mix.likelihood_product
#print axioms DotCM.Mix.likelihood_product
#check @DotCM.Mix.translated_cost
#print axioms DotCM.Mix.translated_cost
