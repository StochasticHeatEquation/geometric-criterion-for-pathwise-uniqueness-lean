import Unified.Local16.Correction
import Unified.Local16.Transfer

/-! The tested equation in the original filtration after the jump change of law.
The approximants use the actual tilted compensator on each window. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open Unified.Clock Unified.Gaussian
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)

/-- No measurability of the exceptional sets is required. -/
theorem tendsto_law_zero (T : ℝ≥0) (E : ℕ → Set Ω)
    (he : Tendsto (fun n => P (E n)) atTop (𝓝 0)) :
    Tendsto (fun n => c.law D hl hu hb T (E n)) atTop (𝓝 0) := by
  let Q := c.law D hl hu hb T
  let : IsProbabilityMeasure Q := c.law_probability D hl hu hb T
  let C := Real.exp ((T : ℝ) * c.cap l)
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  rw [ENNReal.toReal_zero] at ht
  have hr := ENNReal.tendsto_ofReal (ht.const_mul C).sqrt
  rw [mul_zero,Real.sqrt_zero,ENNReal.ofReal_zero] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
    (fun _ => zero_le) fun n => ?_
  change Q (E n) ≤ ENNReal.ofReal (Real.sqrt (C * P.real (E n)))
  rw [← ENNReal.ofReal_toReal (measure_ne_top Q (E n))]
  apply ENNReal.ofReal_le_ofReal
  change Q.real (E n) ≤ _
  have hf := c.transfer D hl hu hb T (measurableSet_toMeasurable P (E n))
  rw [measureReal_def P, measure_toMeasurable] at hf
  refine (measureReal_mono (μ := Q) (subset_toMeasurable P (E n))).trans ?_
  exact (Real.sqrt_sq measureReal_nonneg).symm.le.trans (Real.sqrt_le_sqrt hf)

theorem weak_tilt {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    (h : LocalSolution D c.γ μ X u) (T : ℝ≥0) {f : ℝ → ℝ} (hf : IsTest f) :
    Integrable f (μ : Measure ℝ) ∧
    ∃ J : ℝ≥0 → Ω → ℝ,
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => c.law D hl hu hb T
        {ω | ∃ t ≤ T, ε < |c.newPrimitive l u f (D.N ω) ω n t - J t ω|}) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂c.law D hl hu hb T, ∀ t ≤ T,
        Integrable f (X t ω : Measure ℝ) ∧
        Integrable (deriv (deriv f)) (X t ω : Measure ℝ) ∧
        IntegrableOn (drift X f ω) (Ioc 0 (t : ℝ)) volume ∧
        pair (X t ω) f = pair μ f +
          (1/2 : ℝ) * (∫ s in Ioc (0 : ℝ) (t : ℝ), drift X f ω s) + J t ω +
          ∫ s in Ioc 0 t, ∫ y, c.spatial u f ω s y ∂volume ∂timeMeasure := by
  obtain ⟨hm,I,hi,he⟩ := h.equation f hf
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  simp only [Real.norm_eq_abs] at hB
  have hf' := hf.1.continuous.measurable
  let J := fun t ω => I t ω - ∫ p in before t, c.correction l u f ω p ∂intensity a
  refine ⟨hm,J,?_,(c.law_ae D hl hu hb T).mpr ?_⟩
  · intro ε hε
    have hp := half_pos hε
    have hv : IsIntegral D (markField c.γ u f) I := hi.isIntegral
    apply c.tendsto_law_zero D hl hu hb T
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hv T _ hp)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [(c.tail_zero hl B T).eventually (gt_mem_nhds hp),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (B * c.N ^ c.γ * l))] with n hn hn'
    apply measure_mono
    rintro ω ⟨t,ht,hbad⟩
    refine ⟨t,ht,?_⟩
    have hx := (c.correction_error hl hu hf' hB n hn' (D.N ω) ω ht).trans hn.le
    by_contra! hsmall
    apply hbad.not_ge
    dsimp only [J]
    rw [abs_le] at hx hsmall ⊢
    constructor <;> linarith
  · filter_upwards [he] with ω hw
    intro t _
    obtain ⟨hi,hj,hk,heq⟩ := hw t
    refine ⟨hi,hj,hk,?_⟩
    dsimp only [J]
    rw [heq,c.integrated_drift hl hu hf' hB ω t]
    ring

end Unified.Local16.Control
