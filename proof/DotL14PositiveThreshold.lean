import DotL14FiniteMarginal

/-! Quantitative positive thresholds, with a moment of any real order
above one. Only the last theorem uses weak convergence. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.SpectralMarginal
open SHEClosed.Actual SHEClosed.Actual.Slice
attribute [local instance] Slice.measure_borel Slice.measure_countable

theorem positive_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    {p m K : ℝ} (hp : 1 < p) (hm : 0 < m) (hk : 0 < K)
    (hi : Integrable g P) (hip : Integrable (fun x => g x ^ p) P)
    (lo : m ≤ ∫ x, g x ∂P)
    (up : (∫ x, g x ^ p ∂P) ≤ K ^ (p-1) * (m/4)) :
    ENNReal.ofReal (m / (2*K)) ≤ P {x | m/4 ≤ g x} := by
  let A := K ^ (p-1)
  have hA : 0 < A := Real.rpow_pos_of_pos hk _
  let U := {x | m/4 ≤ g x}
  have hu : MeasurableSet U := measurableSet_le measurable_const hg
  have h0 : Integrable (fun _ : Ω => m/4) P := integrable_const _
  have h1 : Integrable (U.indicator (fun _ : Ω => K)) P :=
    (integrable_const K).indicator hu
  have h2 := hip.const_mul A⁻¹
  have h : (∫ x, g x ∂P) ≤ ∫ x,
      (m/4 + U.indicator (fun _ : Ω => K) x + A⁻¹ * g x ^ p) ∂P := by
    apply integral_mono hi ((h0.add h1).add h2)
    intro x
    change g x ≤ m/4 + U.indicator (fun _ : Ω => K) x + A⁻¹ * g x ^ p
    have hx0 := hn x
    have ht := mul_nonneg (inv_nonneg.mpr hA.le) (Real.rpow_nonneg hx0 p)
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      by_cases hxK : g x ≤ K
      · linarith
      have hKx : K < g x := lt_of_not_ge hxK
      have hpos := hk.trans hKx
      have hfact : A * g x ≤ g x ^ p := by
        calc
          _ ≤ g x ^ (p-1) * g x :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hk.le hKx.le (by linarith)) hx0
          _ = _ := by
            rw [Real.rpow_sub hpos,Real.rpow_one,div_mul_cancel₀ _ hpos.ne']
      have htail := mul_le_mul_of_nonneg_left hfact (inv_nonneg.mpr hA.le)
      rw [← mul_assoc,inv_mul_cancel₀ hA.ne',one_mul] at htail
      linarith
    · rw [Set.indicator_of_notMem hx]
      have hb : ¬ m/4 ≤ g x := hx
      linarith
  have h01 : Integrable (fun x => m/4 + U.indicator (fun _ => K) x) P := h0.add h1
  rw [integral_add h01 h2,integral_add h0 h1,integral_const,
    probReal_univ,one_smul,integral_indicator hu,setIntegral_const,smul_eq_mul,
    integral_const_mul] at h
  have hf : A⁻¹ * (∫ x, g x ^ p ∂P) ≤ m/4 := by
    have he := mul_le_mul_of_nonneg_left up (inv_nonneg.mpr hA.le)
    change A⁻¹ * _ ≤ A⁻¹ * (A * (m/4)) at he
    rw [← mul_assoc,inv_mul_cancel₀ hA.ne',one_mul] at he
    exact he
  have he : m/(2*K) ≤ P.real U := by
    apply (div_le_iff₀ (by positivity : 0 < 2*K)).mpr
    linarith only [h,hf,lo]
  have he' := ENNReal.ofReal_le_ofReal he
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at he'

/-- Positive mass survives under a common lower first moment and a
uniform p-moment cap. Here g can be any nonnegative continuous test. -/
theorem positive_limit {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
    {qn : ℕ → ProbabilityMeasure E} {q : ProbabilityMeasure E}
    {π : Marginal} {read : E → FiniteMeasure ℝ}
    (joint : Tendsto qn atTop (𝓝 q)) (hr : Continuous read)
    (ident : (q : Measure E).map read = (π : Measure (FiniteMeasure ℝ)))
    {g : FiniteMeasure ℝ → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    {p m K : ℝ} (hp : 1 < p) (hm : 0 < m) (hk : 0 < K)
    (budget : ∀ᶠ n in atTop, Integrable (fun x => g (read x)) (qn n : Measure E) ∧
      Integrable (fun x => g (read x) ^ p) (qn n : Measure E) ∧
      m ≤ (∫ x, g (read x) ∂(qn n : Measure E)) ∧
      (∫ x, g (read x) ^ p ∂(qn n : Measure E)) ≤ K ^ (p-1) * (m/4)) :
    ENNReal.ofReal (m/(2*K)) ≤ (π : Measure (FiniteMeasure ℝ)) {x | 0 < g x} := by
  apply positive_from_finite joint hr ident hg (show 0 < m/4 by positivity)
  filter_upwards [budget] with n h
  exact positive_moment (P:=(qn n : Measure E)) (hg.comp hr).measurable
    (fun x => hn (read x)) hp hm hk h.1 h.2.1 h.2.2.1 h.2.2.2

end DotIntegrals.SpectralMarginal
end
