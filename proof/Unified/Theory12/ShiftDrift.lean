import Unified.Theory12.HeatOrder

noncomputable section
open MeasureTheory Filter Topology SheTheorem Set TopologicalSpace
open scoped NNReal ENNReal Matrix
namespace Unified.Theory12

variable {S : Finset ℤ} {T : ℝ≥0} {l : ℝ} {U V M N : ℝ≥0 → S → ℝ}

variable {h : S → ℝ≥0 → ℝ} {e : S → ℝ} {b : ℝ → ℝ}

def pushTerm (h : S → ℝ≥0 → ℝ) (e : S → ℝ) (b : ℝ → ℝ) (V : ℝ≥0 → S → ℝ)
    (i : S) (s : ℝ) := h i s.toNNReal * e i * b (V s.toNNReal i)

def pushPath (h : S → ℝ≥0 → ℝ) (e : S → ℝ) (b : ℝ → ℝ) (V : ℝ≥0 → S → ℝ)
    (t : ℝ≥0) (i : S) := ∫ s in (0:ℝ)..t, pushTerm h e b V i s

/-- The extra drift in lower minus upper has nonpositive sign. -/
theorem shift_sign (hh : ∀ i t, 0 ≤ h i t) (he : ∀ i, 0 ≤ e i) (hb : ∀ x, 0 ≤ b x)
    (V : ℝ≥0 → S → ℝ) (i : S) (s : ℝ) :
    -pushTerm h e b V i s ≤ 0 :=
  neg_nonpos.mpr (mul_nonneg (mul_nonneg (hh _ _) (he i)) (hb _))

theorem shift_square_sign (hh : ∀ i t, 0 ≤ h i t) (he : ∀ i, 0 ≤ e i) (hb : ∀ x, 0 ≤ b x)
    (U V : ℝ≥0 → S → ℝ) (s : ℝ) :
    -2 * ∑ i, max (U s.toNNReal i - V s.toNNReal i) 0 * pushTerm h e b V i s ≤ 0 := by
  apply mul_nonpos_of_nonpos_of_nonneg (by norm_num)
  exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right ..)
    (neg_nonpos.mp (shift_sign hh he hb V i s))

theorem push_mono (hh : ∀ i t, 0 ≤ h i t) (hm : ∀ i, Measurable (h i))
    (hd : ∀ i, ∃ C, ∀ s, h i s ≤ C) (he : ∀ i, 0 ≤ e i)
    (hb : ∀ x, 0 ≤ b x) (hc : Continuous b) (hv : ∀ i, Continuous (fun t => V t i))
    (i : S) : Monotone (fun t => pushPath h e b V t i) := by
  obtain ⟨C,hC⟩ := hd i
  have hi (a t : ℝ) : IntervalIntegrable (pushTerm h e b V i) volume a t := by
    have hh' : IntervalIntegrable (fun s : ℝ => h i s.toNNReal) volume a t := by
      apply (intervalIntegrable_const (c := C)).mono_fun'
        ((hm i).comp measurable_id.real_toNNReal).aestronglyMeasurable
      exact ae_of_all _ fun s => by
        simp only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg (hh i _)]
        exact hC _
    exact (hh'.mul_const (e i)).mul_continuousOn
      (hc.comp ((hv i).comp continuous_real_toNNReal)).continuousOn
  intro a t hat
  dsimp only [pushPath]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a t)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall
    (NNReal.coe_le_coe.mpr hat) fun s => neg_nonpos.mp (shift_sign hh he hb V i s))

end Unified.Theory12
