import Actual.StripEnvelope
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory

/- The single-time Gaussian comparison in Conditional/HeatTail is private.
We use its slice argument at horizon zero, before integration in time. -/
private theorem heat_slice (μ : FiniteMeasure ℝ) {t : ℝ} (ht : 0 < t) (S : Set ℝ) :
    (∫⁻ y in S, Conditional.heat μ t y) = ∫⁻ x, gaussianReal x t.toNNReal S ∂μ.toMeasure := by
  have hv : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  simp only [Conditional.heat, gaussianReal_apply _ hv S]
  apply lintegral_lintegral_swap
  apply Measurable.aemeasurable
  unfold Function.uncurry gaussianPDF gaussianPDFReal
  fun_prop

private theorem translate (x : ℝ) {t : ℝ} (ht : 0 < t) :
    gaussianReal x t.toNNReal =
      (gaussianReal 0 1).map (fun z => Real.sqrt t * z + x) := by
  have hv : (NNReal.mk (Real.sqrt t ^ 2) (sq_nonneg _) : ℝ≥0) = t.toNNReal :=
    NNReal.eq (by
      change Real.sqrt t ^ 2 = (t.toNNReal : ℝ)
      rw [Real.sq_sqrt ht.le, Real.toNNReal_of_nonneg ht.le]
      rfl)
  rw [show (fun z => Real.sqrt t * z + x) = (· + x) ∘ (Real.sqrt t * ·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const, hv, mul_zero, zero_add, mul_one]

private def boundSet (T A : ℝ) : Set (ℝ × ℝ) :=
  {p | A < Real.sqrt (T + 1) * |p.2| + |p.1|}

private theorem measurable_boundSet (T A : ℝ) : MeasurableSet (boundSet T A) :=
  measurableSet_lt measurable_const (show Continuous
    (fun p : ℝ × ℝ => Real.sqrt (T + 1) * |p.2| + |p.1|) by fun_prop).measurable

private theorem slice_bound (μ : FiniteMeasure ℝ) {t T : ℝ} (ht : 0 < t) (hs : t ≤ T + 1)
    (A : ℝ) : (∫⁻ y in {y : ℝ | A < |y|}, Conditional.heat μ t y) ≤
      (μ.toMeasure.prod (gaussianReal 0 1)) (boundSet T A) := by
  rw [heat_slice μ ht, Measure.prod_apply (measurable_boundSet T A)]
  apply lintegral_mono
  intro x
  dsimp only
  rw [translate x ht, Measure.map_apply (by fun_prop)
    (measurableSet_lt measurable_const continuous_abs.measurable)]
  apply measure_mono
  intro z hz
  change A < |Real.sqrt t * z + x| at hz
  apply hz.trans_le
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs) (abs_nonneg z)

def startTail (μ : FiniteMeasure ℝ) (r : ℝ) :=
  (μ.toMeasure.prod (gaussianReal 0 1)) (boundSet 0 r)

theorem start_zero (μ : FiniteMeasure ℝ) : Tendsto (startTail μ) atTop (𝓝 0) := by
  let ν := μ.toMeasure.prod (gaussianReal 0 1)
  have he : (⋂ r : ℝ, boundSet 0 r) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact lt_irrefl (Real.sqrt (0 + 1) * |p.2| + |p.1|) (mem_iInter.mp hp (Real.sqrt (0 + 1) * |p.2| + |p.1|))
  have ht := tendsto_measure_iInter_atTop (μ:=ν) (s:=boundSet 0)
    (fun r => (measurable_boundSet 0 r).nullMeasurableSet)
    (fun _ _ h _ hx => lt_of_le_of_lt h hx) ⟨0, measure_ne_top _ _⟩
  rwa [he,measure_empty] at ht

theorem residual_init (μ : FiniteMeasure ℝ) (hk : 0 < k) {r : ℝ} {ε : ℝ≥0∞}
    (he : ε ≠ ∞) {A : H T →L[ℝ] H T} (hA : LocalBound A r ε) :
    ‖A (deterministic T μ hk)‖ₑ ≤
      radius T * startTail μ r + ε * μ.toMeasure univ := by
  let S := {y : ℝ | r < |y|}
  have hs : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have ht : 0 < 1/(k:ℝ) := by positivity
  have hu : 1/(k:ℝ) ≤ 0+1 := by simpa using (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (show (1:ℝ) ≤ k by exact_mod_cast hk))
  refine (init_bound T μ hk A).trans ?_
  rw [← lintegral_add_compl _ hs]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_right (slice_bound μ ht hu r) (radius T))
    rw [← lintegral_const_mul' _ _ (radius_fin T)]
    apply lintegral_mono
    intro y
    dsimp only
    rw [heat_eq μ ht]
    exact mul_le_mul_left ((hA.1 _).trans (radius_bd ..)) _
  · rw [← init_mass μ hk,← lintegral_const_mul' _ _ he]
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s:=Sᶜ)) le_rfl)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hs.compl] with y hy
    exact mul_le_mul_left (hA.2 _ bot_le _ (not_lt.mp hy)) _

def residualBound (T : ℕ) (μ : FiniteMeasure ℝ) (a γ : ℝ) (C : ℝ≥0∞) (r : ℝ) (ε : ℝ≥0∞) :=
  radius T * startTail μ r + ε * μ.toMeasure univ +
    momentK a C * (radius T * envelope T μ a γ C (tailMass T μ r) +
      ε * envelope T μ a γ C (startMass T μ))

theorem residual_zero (μ : FiniteMeasure ℝ) (hT : 0 < T) (h : Admissible a γ)
    {C : ℝ≥0∞} (hc : C ≠ ∞) {e : ℝ → ℝ≥0∞} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun r => residualBound T μ a γ C r (e r)) atTop (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul (a:=radius T) (start_zero μ) (.inr (radius_fin T))
  have h2 := ENNReal.Tendsto.mul_const (b:=μ.toMeasure univ) he (.inr (measure_ne_top _ _))
  have h3 := ENNReal.Tendsto.const_mul (a:=radius T) (envelope_zero μ hT h C) (.inr (radius_fin T))
  have h4 := ENNReal.Tendsto.mul_const (b:=envelope T μ a γ C (startMass T μ)) he
    (.inr (envelope_fin T μ h C (startMass_fin T μ)))
  have h5 := ENNReal.Tendsto.const_mul (a:=momentK a C) (h3.add h4) (.inr (momentK_fin a hc))
  simpa only [residualBound,mul_zero,zero_mul,add_zero] using (h1.add h2).add h5

open Driven PathSpace
variable [IsProbabilityMeasure P] [F.IsComplete P] (D : MarkedPRM δ P F) (L : Layer δ k)
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hk : 0 < k) (h : Admissible a γ)
local notation "uₖ" => stage D L μ b hk h.range

theorem projection_error [F.IsRightContinuous] (hT : 0 < T) (hn : 2 ≤ k) {C : ℝ≥0∞}
    (hc : C ≠ ∞) (hs : ScaleBound δ (weight L) a C) {r : ℝ} {ε : ℝ≥0∞} (he : ε ≠ ∞)
    {A : H T →L[ℝ] H T} (hA : LocalBound A r ε) :
    (∫⁻ ω, ‖A (X T uₖ ω)‖ₑ ∂P) ≤ residualBound T μ a γ C r ε := by
  refine (lintegral_mono (g:=fun ω => ‖A (deterministic T μ hk)‖ₑ +
    ‖A (X T uₖ ω - deterministic T μ hk)‖ₑ) ?_).trans ?_
  · intro ω
    simpa only [map_sub,add_sub_cancel] using
      eNorm_add_le (A (deterministic T μ hk)) (A (X T uₖ ω - deterministic T μ hk))
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact add_le_add (residual_init μ hk he hA) (residual_noise D L μ b hk h hT hn hc hs he hA)

end SHEClosed.Actual.Tight
