import Unified.Local16.FreeCenter

open MeasureTheory Set Filter Topology Unified.Gaussian SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {T : ℝ≥0} {k γ q C b t R M : ℝ}
  {f g : ℝ → ℝ}
variable {U : ℝ → Ω → ℝ≥0} {a c D E : ℝ}

variable {ε d : ℝ}
theorem free_eventual (hγ : γ < 1) (ha : 0 < a) (hε : 0 < ε) (E d : ℝ) :
    ∀ᶠ M : ℝ in atTop, 0 < M ∧ 2*d ≤ a*M/2 ∧ E*(1+M^γ) ≤ a*M/2 * ε := by
  have hu : Tendsto (fun x : ℝ => x^(γ-1)) atTop (𝓝 0) := by
    rw [show γ-1 = -(1-γ) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hγ)
  have hv : Tendsto (fun x : ℝ => E*(x⁻¹+x^(γ-1))) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).add hu).const_mul E
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (4*d/a),
    hv.eventually (gt_mem_nhds (by positivity : 0 < a/2*ε))] with x hx ht he
  refine ⟨hx,by linarith [(div_le_iff₀ ha).mp ht],?_⟩
  change E*(x⁻¹+x^(γ-1)) < _ at he
  rw [Real.rpow_sub_one hx.ne',← one_div,← add_div,← mul_div_assoc,div_lt_iff₀ hx] at he
  linarith

theorem free_fail {Y : Ω → ℝ} (hi : Integrable Y P) (hq : 1 < q) (hE : 0 ≤ E)
    (h : eLpNorm (fun w => Y w - b) (ENNReal.ofReal q) P ≤ ENNReal.ofReal E)
    {r : ℝ} (hr : 0 < r) (hd : 2*d + r ≤ b) (hb : E ≤ r*ε) :
    P.real {w | Y w < 2*d} ≤ ε := by
  have hj : Integrable (fun w => Y w - b) P := hi.sub (integrable_const _)
  have hu := (eLpNorm_le_eLpNorm_of_exponent_le
    (show 1 ≤ ENNReal.ofReal q by simpa using ENNReal.ofReal_le_ofReal hq.le)).trans h
  rw [eLpNorm_one_eq_lintegral_eNorm hj.1] at hu
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [← integral_norm_eq_lintegral_eNorm hj.1,ENNReal.toReal_ofReal hE] at he
  have hs : {w | Y w < 2*d} ⊆ {w | r ≤ ‖Y w - b‖} := by
    intro w hw
    change Y w < 2*d at hw
    change r ≤ ‖Y w - b‖
    rw [Real.norm_eq_abs]
    linarith [neg_le_abs (Y w - b)]
  refine (measureReal_mono hs).trans (le_of_mul_le_mul_left ?_ hr)
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun w => norm_nonneg _) hj.norm r).trans
    (he.trans hb)

universe v
theorem free_test_failure (hf : Bright f) (hg : IsTest g) (hc : 0 < c) (hD : 0 < D)
    (hk : 0 ≤ k) (hγ : 0 ≤ γ ∧ γ < 1) (hq : 1 < q) (C d : ℝ) (hε : 0 < ε) :
    ∀ᶠ M : ℝ in atTop, ∀ {Ω : Type v} [_m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {T : ℝ≥0}
      {U : ℝ → Ω → ℝ≥0}, (T:ℝ) ∈ Icc (1/2:ℝ) 1 → c*M ≤ pair μ g →
      pair μ (heatKernel 64) ≤ D*M → FreeDensity P X μ T k γ q C U →
      P.real {w | pair (X T w) f < 2*d} ≤ ε := by
  obtain ⟨a,b,ha,hb,h⟩ := free_bounds hf hg hc hD
  obtain ⟨B,hB⟩ := hf.test.2.exists_bound_of_continuous hf.test.1.continuous
  have hB' : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let E := B * (|C| * (1+b^γ)) * volume.real (tsupport f)
  filter_upwards [free_eventual hγ.2 ha hε E d] with M hM
  intro Ω m P hP μ X T U ht hm hu hd
  obtain ⟨hl,hr⟩ := h T ht μ M hm hu
  have hp := hM.1
  have hi := (hd.pair_mean (by linarith [ht.1]) hf.test.1.continuous.measurable hf.nonneg hB).1
  exact free_fail hi hq (by positivity)
    (hd.center ht hk hγ hq hf hb hp hr hB' hB) (by positivity : 0 < a*M/2)
    (by linarith [hM.2.1]) hM.2.2

end Unified.Local16.Control
