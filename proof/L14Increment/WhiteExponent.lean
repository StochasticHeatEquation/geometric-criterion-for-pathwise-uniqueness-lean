import L14Increment.Taylor
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}


namespace Band
theorem white_bounds (a : Stable.Index) (hk : 1 < k) {A : ℝ} (ha : 0 ≤ A) :
    (white a hk).exponent A ∈ Icc ((1-A/k)*A^2) (A^2) := by
  let J := white a hk
  let g (z : ℝ) := (A * J.layer.tag z)^2/2
  have m : Measurable (fun z => (J.layer.tag z)^2) := J.layer.borel.pow_const 2
  have h : Integrable (fun z => (J.layer.tag z)^2) J.measure := by
    refine (integrable_const (μ:=J.measure) ((k:ℝ)^2)).mono_nonneg m.aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) ?_
    filter_upwards [ae_restrict_mem J.layer.measurable] with z hz
    exact pow_le_pow_left₀ (J.layer.limits z hz).1 (J.layer.limits z hz).2 _
  have ig : Integrable g J.measure := by
    unfold g
    simp only [mul_pow]
    exact (h.const_mul _).div_const _
  have eg : (∫ z, g z ∂J.measure) = A^2 := by
    unfold g
    simp only [mul_pow,integral_div,integral_const_mul]
    have e : (∫ z, J.layer.tag z ^ 2 ∂J.measure) = 2 := white_second a hk
    rw [e]
    ring
  constructor
  · rw [← eg,← integral_const_mul]
    refine integral_mono_ae (ig.const_mul _) (J.psi_int ha) ?_
    filter_upwards [ae_restrict_mem J.layer.measurable] with z hz
    have pk : 1 < (k:ℝ) := by exact_mod_cast hk
    have r : J.layer.tag z ≤ 1/k :=
      (whiteMark_bounds pk (coord_band a (lo_pos a hk) (whiteScale_pos pk) hz)).2
    have c : A * J.layer.tag z ≤ A/k := by
      simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left r ha
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left c 1)
      (div_nonneg (sq_nonneg _) zero_le_two)).trans
      (psi_lower (mul_nonneg ha (J.layer.limits z hz).1))
  · rw [← eg]
    refine integral_mono_ae (J.psi_int ha) ig ?_
    filter_upwards [ae_restrict_mem J.layer.measurable] with z hz
    exact psi_upper (mul_nonneg ha (J.layer.limits z hz).1)

theorem white_exponent (a : Stable.Index) {v : ℕ → ℝ} {A : ℝ}
    (pv : ∀ n, 0 ≤ v n) (hv : Tendsto v atTop (𝓝 A)) :
    Tendsto (fun n => (white a (k:=n+2) (by omega)).exponent (v n))
      atTop (𝓝 (A^(2:ℝ))) := by
  have tk : Tendsto (fun n : ℕ => ((n+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub (hv.div_atTop tk)).mul (hv.pow 2)
  rw [sub_zero,one_mul] at h
  rw [Real.rpow_two]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h (hv.pow 2)
    (fun n => (white_bounds a (k:=n+2) (by omega) (pv n)).1)
    (fun n => (white_bounds a (k:=n+2) (by omega) (pv n)).2)

end Band

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Band.white_bounds
#print axioms SHEUnified.L14Increment.Band.white_exponent
