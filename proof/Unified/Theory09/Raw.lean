import Unified.Theory09.Transfer

open MeasureTheory Set Filter Topology
noncomputable section
namespace Unified.Theory09

/-- No second moment of the large physical marks is used. -/
theorem raw_change {C D E A B M x : ℝ}
    (hc : |C| ≤ 1) (hd : |D| ≤ 1) (he : |E| ≤ 1) (hx : 0 ≤ x)
    (ha : |A| ≤ M) (hb : |B-A| ≤ M*x) :
    |B * mix C D E x - A*C| ≤ 5*M*x := by
  have hm := (abs_nonneg _).trans ha
  rw [show B*mix C D E x - A*C =
    (B-A)*mix C D E x + A*(mix C D E x-C) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul hb (mix_unit hc hd he hx) (abs_nonneg _) (mul_nonneg hm hx),
    mul_le_mul ha (mix_change hc hd he hx).1 (abs_nonneg _) hm]

/-- J is a raw test increment evaluated at a physical jump b, with a
uniform linear estimate. The two restrictions split at relative size one
even if q is arbitrarily close to zero. U is the stopped clock rate. -/
theorem raw_split {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (a : Stable.Index) {U q : Ω → ℝ} {H M : ℝ} (hm : 0 ≤ M)
    (hu : Integrable U μ) (hu₀ : ∀ᵐ w ∂μ, 0 ≤ U w)
    (hqm' : Measurable q) (hq : ∀ᵐ w ∂μ, q w ∈ Icc 0 H)
    {J : Ω × ℝ → ℝ} (hj : AEStronglyMeasurable J (μ.prod (Stable.marks a)))
    (hb : ∀ᵐ p ∂μ.prod (Stable.marks a), |J p| ≤ M * (q p.1*p.2)) :
    IntegrableOn (fun p : Ω × ℝ => U p.1 * (J p)^2)
        {p | q p.1*p.2 ≤ 1} (μ.prod (Stable.marks a)) ∧
    IntegrableOn (fun p : Ω × ℝ => U p.1 * |J p|)
        {p | 1 < q p.1*p.2} (μ.prod (Stable.marks a)) := by
  have hf := Measure.quasiMeasurePreserving_fst (μ := μ) (ν := Stable.marks a)
  have hg := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := Stable.marks a)
  have hU := hu.aestronglyMeasurable.comp_quasiMeasurePreserving hf
  have hscale : ∀ᵐ p ∂μ.prod (Stable.marks a), 0 ≤ q p.1*p.2 ∧
      cost (q p.1*p.2) ≤ (H^2+H)*cost p.2 := by
    filter_upwards [hf.ae hq,hg.ae (marks_pos a)] with p h₁ h₂
    exact ⟨mul_nonneg h₁.1 h₂.le,cost_scale h₁.1 h₁.2 h₂.le⟩
  have hsmall : Integrable (fun p : Ω × ℝ => U p.1 * (M^2*((H^2+H)*cost p.2)))
      (μ.prod (Stable.marks a)) :=
    hu.mul_prod (((cost_integrable a).const_mul _).const_mul _)
  have hlarge : Integrable (fun p : Ω × ℝ => U p.1 * (M*((H^2+H)*cost p.2)))
      (μ.prod (Stable.marks a)) :=
    hu.mul_prod (((cost_integrable a).const_mul _).const_mul _)
  have hqm : MeasurableSet {p : Ω × ℝ | q p.1*p.2 ≤ 1} := by
    exact measurableSet_le ((hqm'.comp measurable_fst).mul measurable_snd) measurable_const
  constructor
  · refine hsmall.integrableOn.mono' ((hU.mul (hj.aemeasurable.pow_const 2).aestronglyMeasurable).restrict) ?_
    filter_upwards [ae_restrict_of_ae (hf.ae hu₀), ae_restrict_of_ae hb,
      ae_restrict_of_ae hscale,ae_restrict_mem hqm] with p hp hj' hh hsize
    change q p.1*p.2 ≤ 1 at hsize
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ hp
    have hi := pow_le_pow_left₀ (abs_nonneg _) hj' 2
    rw [sq_abs,mul_pow] at hi
    refine hi.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M))
    have h := hh.2
    rw [cost,min_eq_left (by nlinarith [hh.1] : (q p.1*p.2)^2 ≤ q p.1*p.2)] at h
    exact h
  · refine hlarge.integrableOn.mono' ((hU.mul hj.norm).restrict) ?_
    filter_upwards [ae_restrict_of_ae (hf.ae hu₀), ae_restrict_of_ae hb,
      ae_restrict_of_ae hscale,ae_restrict_mem
      (measurableSet_lt measurable_const ((hqm'.comp measurable_fst).mul measurable_snd))]
      with p hp hj' hh hsize
    change 1 < q p.1*p.2 at hsize
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (abs_nonneg _))]
    refine mul_le_mul_of_nonneg_left (hj'.trans (mul_le_mul_of_nonneg_left ?_ hm)) hp
    have h := hh.2
    rw [cost,min_eq_right (by nlinarith : q p.1*p.2 ≤ (q p.1*p.2)^2)] at h
    exact h

#print axioms raw_change
#print axioms raw_split
end Unified.Theory09
