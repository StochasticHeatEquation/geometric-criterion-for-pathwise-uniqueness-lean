import Actual.Usual

/-! Recover point values from interior open-interval means.  In particular,
neither endpoint of the tested interval needs to be the observation time. -/

noncomputable section
open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology
namespace SHEUnified.L14Increment.IntervalPast

variable {s r C a b : ℝ} {f : ℝ → ℝ}

/-- The open-interval convention used by the past-event tests. -/
def mean (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (∫ t in Ioo a b, f t) / (b - a)

theorem mean_eq_average (f : ℝ → ℝ) (hab : a < b) :
    mean f a b = ⨍ t in Ioo a b, f t := by
  rw [mean, setAverage_eq, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab.le),
    smul_eq_mul, div_eq_inv_mul]

/-- Real measurability of a right-continuous reading is automatic on the
time window. This avoids asking for joint measurability of the process. -/
private theorem indicator_meas
    (hrc : ∀ u ∈ Ico s r, ContinuousWithinAt f (Ioi u) u) :
    Measurable ((Ico s r).indicator f) := by
  suffices h : IsRightContinuous ((Ico s r).indicator f) from h.measurable
  intro u
  change Tendsto _ (𝓝[>] u) (𝓝 _)
  by_cases hu : s ≤ u
  · by_cases hv : u < r
    · rw [indicator_of_mem (show u ∈ Ico s r from ⟨hu, hv⟩)]
      apply (hrc u ⟨hu, hv⟩).tendsto.congr'
      filter_upwards [Ioo_mem_nhdsGT hv] with v h
      exact (indicator_of_mem (show v ∈ Ico s r from ⟨hu.trans h.1.le, h.2⟩) f).symm
    · rw [indicator_of_notMem (show u ∉ Ico s r from fun h => hv h.2)]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with v h
      exact (indicator_of_notMem (show v ∉ Ico s r from fun k =>
        hv (lt_trans (mem_Ioi.mp h) k.2)) f).symm
  · rw [indicator_of_notMem (show u ∉ Ico s r from fun h => hu h.1)]
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (lt_of_not_ge hu)] with v h
    exact (indicator_of_notMem (show v ∉ Ico s r from fun k => h.2.not_ge k.1) f).symm

theorem integrable_window
    (hrc : ∀ u ∈ Ico s r, ContinuousWithinAt f (Ioi u) u)
    (hb : ∀ u ∈ Ico s r, ‖f u‖ ≤ C) (ha : s < a) (hr : b < r) :
    IntegrableOn f (Ioo a b) := by
  have inside {u} (hu : u ∈ Ioo a b) : u ∈ Ico s r :=
    ⟨(ha.trans hu.1).le, hu.2.trans hr⟩
  apply Integrable.of_bound _ C
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact hb u (inside hu)
  · apply (indicator_meas hrc).aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact indicator_of_mem (inside hu) f

private theorem subwindow {u : ℝ} {D : Set ℝ} (hu : u ∈ Ico s r) (hD : D ∈ 𝓝[>] u) :
    ∃ a b, s < a ∧ a < b ∧ b < r ∧ Ioo a b ⊆ D := by
  obtain ⟨w, hw, hwD⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hu.2).mp hD
  obtain ⟨a, hua, ha⟩ := exists_between (lt_min (mem_Ioi.mp hw) hu.2)
  obtain ⟨b, hab, hb⟩ := exists_between ha
  exact ⟨a, b, hu.1.trans_lt hua, hab, hb.trans_le (min_le_right _ _),
    fun _ h => hwD ⟨hua.trans h.1, h.2.trans (hb.trans_le (min_le_left _ _))⟩⟩

private theorem nonzero (hab : a < b) : volume (Ioo a b) ≠ 0 := by
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)

/-- Right continuity determines even the value at the left cut from means
on strictly later intervals. There is no claim at the terminal time. -/
theorem eq_of_means
    (hrc : ∀ u ∈ Ico s r, ContinuousWithinAt f (Ioi u) u)
    (hb : ∀ u ∈ Ico s r, ‖f u‖ ≤ C)
    (hm : ∀ a b c d, s < a → a < b → b < r → s < c → c < d → d < r →
      mean f a b = mean f c d)
    {u v : ℝ} (hu : u ∈ Ico s r) (hv : v ∈ Ico s r) : f u = f v := by
  have below {x y : ℝ} (hx : x ∈ Ico s r) (hy : y ∈ Ico s r) : ¬ f x < f y := by
    intro h
    obtain ⟨q, hxq, hqy⟩ := exists_between h
    obtain ⟨a, b, ha, hab, hb', hxw⟩ :=
      subwindow (D := f ⁻¹' Iio q) hx ((hrc x hx).tendsto (Iio_mem_nhds hxq))
    obtain ⟨c, d, hc, hcd, hd, hyw⟩ :=
      subwindow (D := f ⁻¹' Ioi q) hy ((hrc y hy).tendsto (Ioi_mem_nhds hqy))
    obtain ⟨z, hz, h₁⟩ := exists_setAverage_le (nonzero hab) (by simp [Real.volume_Ioo])
      (integrable_window hrc hb ha hb')
    obtain ⟨w, hw, h₂⟩ := exists_le_setAverage (nonzero hcd) (by simp [Real.volume_Ioo])
      (integrable_window hrc hb hc hd)
    rw [← mean_eq_average f hab, hm a b c d ha hab hb' hc hcd hd,
      mean_eq_average f hcd] at h₁
    exact (show f z < q from hxw hz).not_ge
      ((show q < f w from hyw hw).le.trans (h₂.trans h₁))
  exact le_antisymm (le_of_not_gt (below hv hu)) (le_of_not_gt (below hu hv))

end SHEUnified.L14Increment.IntervalPast
end
#print axioms SHEUnified.L14Increment.IntervalPast.mean_eq_average
#print axioms SHEUnified.L14Increment.IntervalPast.integrable_window
#print axioms SHEUnified.L14Increment.IntervalPast.eq_of_means
