import L14Term.Uniform
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Local16
open Unified.Local17.Physical
open scoped NNReal ENNReal
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable

noncomputable section
namespace SHEUnified.L14Term

/-- Compact containment for laws on finite measures; no completeness
assumption on a chosen weak metric is required. -/
theorem tight_of_convergent {p : ℕ → ProbabilityMeasure FM} {q : ProbabilityMeasure FM}
    (h : Tendsto p atTop (𝓝 q)) : IsTightMeasureSet (range fun n => (p n).toMeasure) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hp
  by_cases he : 1 ≤ ε
  · refine ⟨∅, isCompact_empty, ?_⟩
    rintro _ ⟨n,rfl⟩
    simpa using he
  obtain ⟨u,_,hd,hu⟩ :
      ∃ u, StrictAnti u ∧ (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  have pick (m : ℕ) : ∃ k, ∀ n, (p n).toMeasure (U (u m) k)ᶜ ≤
      ε * 2 ^ (-1 - (m:ℤ)) := by
    apply uniform_U h (hd m)
    · simpa using ⟨hp,ENNReal.zpow_pos (by simp) (by simp) (-1 - (m:ℤ))⟩
    · exact Left.mul_le_one (le_of_not_ge he) (ENNReal.zpow_le_one_of_nonpos
        (by norm_num) (by simp [sub_eq_add_neg,add_nonpos]))
  choose k bound using pick
  let K (m : ℕ) := Icc (-(k m:ℝ)) (k m:ℝ)
  have hc := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
    (k 0 : ℝ≥0) hu (K:=K) (fun _ => isCompact_Icc) (Or.inl inferInstance)
  refine ⟨_,hc,?_⟩
  rintro _ ⟨n,rfl⟩
  have sub : (⋂ m, U (u m) (k m)) ⊆
      {μ : FM | μ.mass ≤ (k 0:ℝ≥0) ∧ ∀ m, μ (K m)ᶜ ≤ u m} := by
    intro μ hμ
    have H (m : ℕ) : μ.mass < (k m:ℝ≥0) ∧ μ.toMeasure (outer (k m)) < (u m:ℝ≥0∞) :=
      mem_iInter.mp hμ m
    refine ⟨(H 0).1.le, fun m => ENNReal.coe_le_coe.mp ?_⟩
    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact (measure_mono (compl_subset_compl.mpr Ioo_subset_Icc_self)).trans (H m).2.le
  apply le_trans (measure_mono (compl_subset_compl.mpr sub))
  rw [compl_iInter]
  refine le_trans (measure_iUnion_le _) ((tsum_le_tsum fun m => bound m n).trans ?_)
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_two_zpow_neg_add_one,mul_one]

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.tight_of_convergent
