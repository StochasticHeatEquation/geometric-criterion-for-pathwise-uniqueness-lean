import Actual.WeakLaw
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit

variable {a γ : ℝ}
theorem shift_sub (hg : 0 < γ) (hg' : γ ≤ 1) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (n : ℕ) (r s : ℝ≥0) :
    |(ENNReal.ofReal ((min (r:ℝ) n + ξ)^γ - ξ^γ)).toReal -
      (ENNReal.ofReal ((min (s:ℝ) n + ξ)^γ - ξ^γ)).toReal| ≤ |(r:ℝ)-s|^γ := by
  have hm (u : ℝ≥0) : 0 ≤ ((min (u:ℝ) n + ξ)^γ - ξ^γ) :=
    sub_nonneg.mpr (Real.rpow_le_rpow hξ (le_add_of_nonneg_left (by positivity)) hg.le)
  rw [ENNReal.toReal_ofReal (hm r),ENNReal.toReal_ofReal (hm s)]
  have h (u v : ℝ≥0) :
      (min (u:ℝ) n + ξ)^γ ≤ |(u:ℝ)-v|^γ + (min (v:ℝ) n + ξ)^γ := by
    refine le_trans (Real.rpow_le_rpow (by positivity : 0 ≤ min (u:ℝ) n + ξ) ?_ hg.le)
      (Real.rpow_add_le_add_rpow (abs_nonneg _) (by positivity) hg.le hg')
    rcases le_total (v:ℝ) n with hv|hv
    · rw [min_eq_left hv]
      linarith [min_le_left (u:ℝ) (n:ℝ),le_abs_self ((u:ℝ)-v)]
    · rw [min_eq_right hv]
      linarith [min_le_right (u:ℝ) (n:ℝ),abs_nonneg ((u:ℝ)-v)]
  have h' := h s r
  rw [abs_sub_comm] at h'
  exact abs_le.mpr ⟨by linarith,by linarith [h r s]⟩

theorem clip_sub (b : Scheme a) (hg : 0 < γ) (hg' : γ ≤ 1)
    (k : ℕ) (y : ℝ) (r s : ℝ≥0) :
    |(coefficient b γ k y r).toReal - (coefficient b γ k y s).toReal| ≤ |(r:ℝ)-s|^γ := by
  classical
  have h : 0 ≤ |(r:ℝ)-s|^γ := by positivity
  by_cases hy : |y| ≤ k
  · cases b with
    | power => simpa only [coefficient,ite_eq_left hy] using
        shift_sub hg hg' (by positivity : 0 ≤ 1/(k:ℝ)) k r s
    | regularized ξ hξ A _ _ _ =>
      by_cases hA : y ∈ A
      · simpa only [coefficient,ite_eq_left hy,ite_eq_left hA] using shift_sub hg hg' hξ.le k r s
      · simpa [coefficient,hA] using h
  · simpa [coefficient,hy] using h

theorem clip_le (b : Scheme a) (hg : 0 < γ) (hg' : γ ≤ 1)
    (k : ℕ) (y : ℝ) (r : ℝ≥0) :
    (coefficient b γ k y r).toReal ≤ (r:ℝ)^γ := by
  have hs := clip_sub b hg hg' k y r 0
  have he : (coefficient b γ k y 0).toReal = 0 := by
    classical
    cases b <;> simp [coefficient]
  simpa only [he,NNReal.coe_zero,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg (NNReal.coe_nonneg r)] using hs

def finalValue (b : Scheme a) (γ y : ℝ) (r : ℝ≥0) : ℝ :=
  amplitude b γ (fun _ (_:Unit) _ => r) 0 () y

theorem clip_limit (b : Scheme a) (hg : 0 < γ) (y : ℝ) (r : ℝ≥0) :
    Tendsto (fun k => (coefficient b γ k y r).toReal) atTop (𝓝 (finalValue b γ y r)) := by
  classical
  have hu : ∀ᶠ k : ℕ in atTop, |y| ≤ (k:ℝ) ∧ (r:ℝ) ≤ k :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |y|)).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (r:ℝ)))
  cases b with
  | power =>
    have hl : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h := ((tendsto_const_nhds (x:=(r:ℝ))).add hl).rpow_const (p:=γ) (.inr hg.le)
    have hh := h.sub (hl.rpow_const (p:=γ) (.inr hg.le))
    rw [add_zero,Real.zero_rpow hg.ne',sub_zero] at hh
    simp only [finalValue,amplitude,Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg r) _)]
    apply hh.congr'
    filter_upwards [hu] with k hk
    simp only [coefficient,ite_eq_left hk.1,min_eq_left hk.2]
    exact (ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.rpow_le_rpow (by positivity)
      (le_add_of_nonneg_left (NNReal.coe_nonneg r)) hg.le))).symm
  | regularized ξ hξ A _ _ _ =>
    apply tendsto_const_nhds.congr'
    filter_upwards [hu] with k hk
    by_cases hy : y ∈ A <;> simp [finalValue,amplitude,coefficient,hk.1,min_eq_left hk.2,hy,
      ENNReal.toReal_ofReal',Real.coe_toNNReal']

theorem clip_meas {U : Type*} [MeasurableSpace U] {y : U → ℝ} {r : U → ℝ≥0}
    (b : Scheme a) (γ : ℝ) (k : ℕ) (hy : Measurable y) (hr : Measurable r) :
    Measurable (fun z => (coefficient b γ k (y z) (r z)).toReal) := by
  classical
  have hv := NNReal.continuous_coe.measurable.comp hr
  apply Measurable.ennreal_toReal
  unfold coefficient
  apply Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hy) measurable_const) _ measurable_const
  cases b with
  | power => exact ((((hv.min measurable_const).add_const _).pow_const γ).sub_const _).ennreal_ofReal
  | regularized ξ _ A hA _ _ =>
    exact Measurable.ite (hy hA.measurableSet)
      ((((hv.min measurable_const).add_const _).pow_const γ).sub_const _).ennreal_ofReal measurable_const
end SHEClosed.Actual.Limit
