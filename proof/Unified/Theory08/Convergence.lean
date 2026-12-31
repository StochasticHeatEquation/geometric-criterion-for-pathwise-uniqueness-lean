import Unified.Theory08.Scale
import Mathlib.Analysis.Calculus.Taylor

open MeasureTheory Set
noncomputable section
namespace Unified.Theory08

variable {u B : ℝ → ℝ} {z a b e : ℝ}

theorem quadratic (hu : ContDiffOn ℝ 2 u (Ici 0)) :
    ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 2, ‖compError u x‖ ≤ M * x^2 := by
  have hs : Icc (0 : ℝ) 2 ⊆ Ici 0 := Icc_subset_Ici_self
  obtain ⟨M, hM⟩ := exists_taylor_mean_remainder_bound (n := 1) (hu.mono hs)
  have hd := ((hu.differentiableOn (by norm_num) 0 self_mem_Ici).hasDerivWithinAt.mono hs)
  have he := hd.derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 2) 0
    (left_mem_Icc.mpr (by norm_num)))
  refine ⟨M, fun x hx => ?_⟩
  have h := hM x hx
  rw [taylorWithinEval_succ u 0] at h
  simpa [compError, rightD, taylor_within_zero_eval, he, smul_eq_mul, sub_add_eq_sub_sub] using h

theorem Profile.regular (h : Profile u B z a b e) (hz : 0 < z)
    (hb : ContDiffOn ℝ 2 B (Ioi 0)) : ContDiffOn ℝ 2 u (Ici 0) := by
  have h1 : ContDiffOn ℝ 2 (fun x : ℝ => z*(1+x)) (Ici 0) := by fun_prop
  have h2 := hb.comp h1 (by
    intro x hx
    change 0 ≤ x at hx
    change 0 < z*(1+x)
    positivity)
  have h3 : ContDiffOn ℝ 2 (factor a b e) (Ici 0) := by
    unfold factor
    fun_prop (disch := intro x hx; change 0 ≤ x at hx; positivity)
  exact (h2.mul h3).congr (fun x hx => h x hx)

theorem Profile.linear (h : Profile u B z a b e) (hz : 0 < z)
    {M : ℝ} (hb : ∀ y : ℝ, 0 < y → |B y| ≤ M) :
    ∃ L : ℝ, ∀ x : ℝ, 1 < x → ‖compError u x‖ ≤ L*x := by
  refine ⟨M*(|a|+|b|+|e|) + |u 0| + |rightD u 0|, fun x hx => ?_⟩
  have xp : 0 < x := by linarith
  have hq : |x^2/(1+x)| ≤ x := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  have hf : |factor a b e x| ≤ (|a|+|b|+|e|)*x := by
    unfold factor
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hl := abs_add_le a (b*x)
    rw [abs_mul, abs_of_pos xp] at hl
    nlinarith [mul_le_mul_of_nonneg_left hq (abs_nonneg e),
      mul_le_mul_of_nonneg_left hx.le (abs_nonneg a)]
  have hu : |u x| ≤ M*((|a|+|b|+|e|)*x) := by
    rw [h x xp.le, abs_mul]
    exact mul_le_mul (hb _ (by positivity)) hf (abs_nonneg _) ((abs_nonneg _).trans (hb z hz))
  rw [Real.norm_eq_abs, compError]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos xp]
  nlinarith [abs_sub (u x) (u 0), mul_le_mul_of_nonneg_left hx.le (abs_nonneg (u 0))]

theorem stable_integrable (α : Stable.Index) (hu : ContDiffOn ℝ 2 u (Ici 0))
    (hl : ∃ L : ℝ, ∀ x : ℝ, 1 < x → ‖compError u x‖ ≤ L*x) :
    IntegrableOn (fun x => compError u x * Stable.density α x) (Ioi 0) := by
  obtain ⟨M, hM⟩ := quadratic hu
  obtain ⟨L, hL⟩ := hl
  have hc : ContinuousOn (compError u) (Ici 0) :=
    (hu.continuousOn.sub continuousOn_const).sub (continuousOn_id.mul continuousOn_const)
  have hs : IntegrableOn (compError u) (Ioo 0 2) (Stable.marks α) := by
    refine ((Stable.small_square α (by norm_num : (0:ℝ) < 2)).integrable.const_mul M).mono'
      ((hc.mono (show Ioo (0:ℝ) 2 ⊆ Ici 0 from fun _ hx => hx.1.le)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hM x ⟨hx.1.le,hx.2.le⟩
  have ht : IntegrableOn (compError u) (Ioi 1) (Stable.marks α) := by
    refine ((Stable.large_first α zero_lt_one).integrable.const_mul L).mono'
      ((hc.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr zero_le_one))).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact hL x hx
  have hi : IntegrableOn (compError u) (Ioi 0) (Stable.marks α) := by
    apply (hs.union ht).mono_set
    intro x hx
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx,h⟩
    exact Or.inr (show 1 < x by linarith)
  rw [IntegrableOn, Stable.marks, restrict_withDensity measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_self,
    integrable_withDensity_iff_integrable_smul' (Stable.measurable_density α).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [ENNReal.toReal_ofReal (Stable.density_pos α hx).le, smul_eq_mul, mul_comm]

end Unified.Theory08
