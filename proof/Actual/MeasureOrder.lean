import Actual.LimitOrder
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]

theorem measure_order_test {μ ν : FiniteMeasure ℝ}
    (h : ∀ f : ℝ →ᵇ ℝ, (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) :
    μ.toMeasure ≤ ν.toMeasure := by
  apply Measure.le_iff.mpr
  intro A hA
  by_contra! ht
  obtain ⟨K,hK,hc,hk⟩ := hA.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) ht
  obtain ⟨U,hu,ho,hlt⟩ := Measure.OuterRegular.outerRegular hA _ hk
  obtain ⟨g,hg,hg',hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hc ho (hK.trans hu)
  let f : ℝ →ᵇ ℝ := (⟨g,hasCompactSupport_def.mpr hg'⟩ : CompactlySupportedContinuousMap ℝ ℝ).toBoundedContinuousFunction
  have h0 (x) : 0 ≤ f x := (hb.2 x).1
  have h1 (x) : K.indicator (fun _ => (1:ℝ)) x ≤ f x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (hg hx).ge
    rw [indicator_of_notMem hx]
    exact h0 x
  have h2 (x) : f x ≤ U.indicator (fun _ => (1:ℝ)) x := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (hb.2 x).2
    rw [indicator_of_notMem hx]
    exact (image_eq_zero_of_notMem_tsupport (mt (@hb.1 x) hx)).le
  have he := (integral_mono ((integrable_const _).indicator hc.measurableSet)
    (f.integrable μ.toMeasure) h1).trans ((h f h0).trans
    (integral_mono (f.integrable ν.toMeasure) ((integrable_const _).indicator ho.measurableSet) h2))
  rw [integral_indicator hc.measurableSet,integral_indicator ho.measurableSet,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    measureReal_def,measureReal_def,ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)] at he
  exact hlt.not_ge he

theorem measure_order_closed :
    IsClosed {p : FiniteMeasure ℝ × FiniteMeasure ℝ | p.1.toMeasure ≤ p.2.toMeasure} := by
  let L (f : ℝ →ᵇ ℝ) (m : FiniteMeasure ℝ) := ∫ x, f x ∂m
  have hc (f) : Continuous (L f) :=
    FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id f
  have he : {p : FiniteMeasure ℝ × FiniteMeasure ℝ | p.1.toMeasure ≤ p.2.toMeasure} =
      ⋂ f, ⋂ (_ : ∀ x, 0 ≤ (f : ℝ →ᵇ ℝ) x), {p | L f p.1 ≤ L f p.2} := by
    ext p
    simp only [mem_ofPred_eq,mem_iInter]
    refine ⟨fun h f hf => ?_,measure_order_test⟩
    exact integral_mono_measure h (ae_of_all _ hf) (f.integrable _)
  rw [he]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_le ((hc f).comp continuous_fst) ((hc f).comp continuous_snd)

end SHEClosed.Actual.Tight.Series
