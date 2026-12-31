import SheTheorem.ConvolutionEnergy

open MeasureTheory Set SheTheorem
noncomputable section
namespace Unified.Window

def restrictTime (T : ℝ) (f : ℝ × ℝ → ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo 0 T}.indicator f

variable {T t n M : ℝ} {f : ℝ × ℝ → ℝ}

/-- Finite space support and a uniform bound suffice on each finite time window. -/
theorem square (T : ℝ) (hf : Measurable f)
    (h : ∀ p, |f p| ≤ (Icc (-n) n).indicator (fun _ => M) p.2) :
    MemLp (restrictTime T f) 2 volume := by
  let B := (Ioo 0 T) ×ˢ Icc (-n) n
  have hm : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Icc
  have hB : (volume : Measure (ℝ × ℝ)) B ≠ ⊤ := by
    change ((volume : Measure ℝ).prod volume) (Ioo 0 T ×ˢ Icc (-n) n) ≠ ⊤
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Icc]
    finiteness
  refine (memLp_indicator_const 2 hm.nullMeasurableSet M (.inr hB)).mono
    (hf.indicator (measurable_fst measurableSet_Ioo)).aestronglyMeasurable ?_
  filter_upwards with p
  have hp := h p
  by_cases ht : p.1 ∈ Ioo 0 T
  · rw [restrictTime, indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo 0 T} from ht),
      Real.norm_eq_abs, Real.norm_eq_abs]
    refine hp.trans ?_
    simpa [B, indicator, ht] using le_abs_self ((Icc (-n) n).indicator (fun _ => M) p.2)
  · rw [restrictTime, indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 ∈ Ioo 0 T} from ht), norm_zero]
    exact norm_nonneg _

theorem integral_eq (ht : 0 < t) (htT : t ≤ T) (x : ℝ)
    (hf : MemLp (restrictTime T f) 2 volume) :
    (∫ p, convolutionKernel t x p * restrictTime T f p) =
      ∫ s in Ioo 0 t, ∫ y, heatKernel (t-s) (x-y) * f (s,y) := by
  have hk := (memLp_two_iff_integrable_sq
    (measurable_convolutionKernel t x).aestronglyMeasurable).mpr
      (integrable_sq_convolutionKernel ht.le x)
  refine (integral_prod (fun p => convolutionKernel t x p * restrictTime T f p) (hk.integrable_mul hf)).trans ?_
  rw [ ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ Ioo 0 t
  · have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le htT⟩
    simp [convolutionKernel, restrictTime, indicator, hs, hsT.2, hs.1, hs.2]
  · have hn : ¬ (0 < s ∧ s < t) := hs
    simp [convolutionKernel, indicator, hs, hn]

end Unified.Window
