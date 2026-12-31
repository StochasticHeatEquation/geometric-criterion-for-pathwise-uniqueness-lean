import OriginalDynkin

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory13.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} {p : ℝ → Ω → ℝ} {T : ℝ}

variable {D : Finset ℤ} {l α ε ξ γ : ℝ} {e x w : State} {κ : Measure ℝ}

/-- The power is taken after summing against the test on one cell. -/
theorem forward_rate (ha : 0 < α) (hξ : 0 < ξ) (hg : 0 ≤ γ)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1)
    (hx : ∀ i ∈ D, 0 ≤ x i) (hw : ∀ i ∈ D, 0 ≤ w i) :
    logRate D l α e (exponent ξ γ α) x w =
    -(l * ∑ i ∈ D, w i * heat D l x i) +
      l * ∑ i ∈ D, (w i * (e i * Theory12.sigma0 ξ γ (x i)))^α := by
  unfold logRate
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  have hb := Theory12.sigma0_nonneg hξ hg (x i)
  have hA : exponent ξ γ α (x i) = Theory12.sigma0 ξ γ (x i) ^ α := by
    simp only [exponent, Theory12.sigma0, max_eq_right (hx i hi)]
  rcases he i hi with h | h
  · simp [h, Real.zero_rpow ha.ne']
  · rw [h, one_mul, one_mul, hA, Real.mul_rpow (hw i hi) hb]

/-- The coefficient in a site equation has the factor sqrt(2)/l. -/
theorem white_rate (hl : 0 < l) (hξ : 0 < ξ) (hg : 0 ≤ γ)
    (hx : ∀ i ∈ D, 0 ≤ x i) (hw : ∀ i ∈ D, 0 ≤ w i) :
    logRate D l 2 (fun _ => 1) (exponent ξ γ 2) x w =
    -(l * ∑ i ∈ D, w i * heat D l x i) +
      (1/2 : ℝ) * ∑ i ∈ D, l * (l * w i * (Real.sqrt 2 / l * Theory12.sigma0 ξ γ (x i)))^2 := by
  rw [forward_rate (by norm_num) hξ hg (fun _ _ => Or.inr rfl) hx hw]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [one_mul, Real.rpow_two, mul_pow, div_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  field_simp
  <;> ring

/-- The compensating ODE uses the FIRST cut moment. A jump adds z/l;
the exponential increment is exp(-xᵢ z)-1. -/
theorem dual_rate (hε : 0 < ε) (hr : Represents κ ξ γ α)
    (hx : ∀ i ∈ D, 0 ≤ x i) :
    logRate D l α e (truncated κ ε) x w =
      -(l * ∑ i ∈ D, x i * (heat D l w i - (∫ z in Ici ε, z ∂κ) * e i * (w i)^α)) +
       ∑ i ∈ D, l * e i * (w i)^α * (∫ z in Ici ε, Real.exp (-(x i * z)) - 1 ∂κ) := by
  unfold logRate
  rw [← heat_symmetric D l x w]
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold truncated
  rw [← dual_site _ (first_cut hε hr) (hr _ (hx i hi)).1]
  ring

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.forward_rate
#print axioms Unified.Theory13.DC30.forward_rate
#check Unified.Theory13.DC30.white_rate
#print axioms Unified.Theory13.DC30.white_rate
#check Unified.Theory13.DC30.dual_rate
#print axioms Unified.Theory13.DC30.dual_rate
