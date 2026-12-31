/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/HeatTail.lean. -/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! Uniform heat tails for the mean measures in marked-clock-proof.tex.
The same standard normal variable works for all times in (0,T+1]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace G17Closed.Conditional

noncomputable def heat (μ : FiniteMeasure ℝ) (t y : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, gaussianPDF x t.toNNReal y ∂μ.toMeasure

noncomputable def box (T : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo 0 T)).prod volume

def outside (A : ℝ) : Set (ℝ × ℝ) := {p | A < |p.2|}

theorem measurable_outside (A : ℝ) : MeasurableSet (outside A) :=
  measurableSet_lt measurable_const (continuous_abs.comp continuous_snd).measurable

theorem measurable_heat (μ : FiniteMeasure ℝ) :
    Measurable (fun p : ℝ × ℝ => heat μ p.1 p.2) := by
  unfold heat
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry gaussianPDF gaussianPDFReal
  fun_prop

private theorem heat_slice (μ : FiniteMeasure ℝ) {t : ℝ} (ht : 0 < t) (S : Set ℝ) :
    (∫⁻ y in S, heat μ t y) = ∫⁻ x, gaussianReal x t.toNNReal S ∂μ.toMeasure := by
  have hv : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
  simp only [heat, gaussianReal_apply _ hv S]
  apply lintegral_lintegral_swap
  apply Measurable.aemeasurable
  unfold Function.uncurry gaussianPDF gaussianPDFReal
  fun_prop

private theorem heat_box (μ : FiniteMeasure ℝ) (T u : ℝ) (S : Set ℝ) :
    (∫⁻ p in (univ : Set ℝ) ×ˢ S, heat μ (p.1 + u) p.2 ∂box T) =
      ∫⁻ t in Ioo 0 T, ∫⁻ y in S, heat μ (t + u) y := by
  rw [box, ← Measure.prod_restrict, Measure.restrict_univ]
  exact lintegral_prod _ ((measurable_heat μ).comp
    ((measurable_fst.add measurable_const).prodMk measurable_snd)).aemeasurable

theorem heat_mass (μ : FiniteMeasure ℝ) {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 2 ≤ n) :
    (∫⁻ p, heat μ (p.1 + 1 / (n : ℝ)) p.2 ∂box T) =
      ENNReal.ofReal T * μ.toMeasure univ := by
  have _ := hT
  have h := heat_box μ T (1 / (n : ℝ)) univ
  rw [univ_prod_univ, Measure.restrict_univ, Measure.restrict_univ] at h
  rw [h]
  have hu : 0 < 1 / (n : ℝ) := by positivity
  calc
    _ = ∫⁻ _t in Ioo 0 T, μ.toMeasure univ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simpa using heat_slice μ (add_pos ht.1 hu) univ
    _ = _ := by simp [Real.volume_Ioo, mul_comm]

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
    (A : ℝ) : (∫⁻ y in {y : ℝ | A < |y|}, heat μ t y) ≤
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

theorem heat_tail (μ : FiniteMeasure ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun A : ℝ => ⨆ n : ℕ, ⨆ _ : 2 ≤ n,
      ∫⁻ p in outside A, heat μ (p.1 + 1 / (n : ℝ)) p.2 ∂box T) atTop (𝓝 0) := by
  have _ := hT
  let ν := μ.toMeasure.prod (gaussianReal 0 1)
  have he : (⋂ A : ℝ, boundSet T A) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact lt_irrefl (Real.sqrt (T + 1) * |p.2| + |p.1|) (mem_iInter.mp hp (Real.sqrt (T + 1) * |p.2| + |p.1|))
  have ht := tendsto_measure_iInter_atTop (μ := ν) (s := boundSet T)
    (fun A => (measurable_boundSet T A).nullMeasurableSet)
    (fun _ _ h _ hx => lt_of_le_of_lt h hx) ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at ht
  have hb := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal T) ht
    (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => zero_le) ?_
  intro A
  refine iSup_le fun n => iSup_le fun hn => ?_
  have ho : outside A = (univ : Set ℝ) ×ˢ {y : ℝ | A < |y|} := by
    ext p
    simp [outside]
  rw [ho, heat_box]
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hu : 0 < 1 / (n : ℝ) := by positivity
  calc
    _ ≤ ∫⁻ _t in Ioo 0 T, ν (boundSet T A) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
      exact slice_bound μ (add_pos ht'.1 hu)
        (add_le_add ht'.2.le (one_div_le_one_div_of_le zero_lt_one hn1 |>.trans (by simp))) A
    _ = _ := by simp [Real.volume_Ioo, mul_comm]

end G17Closed.Conditional
