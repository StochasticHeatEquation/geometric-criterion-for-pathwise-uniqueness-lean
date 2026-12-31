import Unified.Local16.VectorSmall

/-! A real-valued majorant controls the Hilbert small and large parts
through the same scalar cost as in BridgeBudget. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Vector

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E}
  {g : Ω × Point → ℝ} {Q : Measure Ω} [IsProbabilityMeasure Q]

theorem one_of_dom (h : Pred F H) (hg : SimpleWindow a F g)
    (hd : ∀ z, ‖H z‖ ≤ |g z|) (T : ℝ≥0) :
    Integrable H (Q.prod ((intensity a).restrict (before T))) := by
  obtain ⟨A,hA⟩ := hg.support
  obtain ⟨B,hB⟩ := hg.bounded
  have hi := MarkedPRM.finite_integrable A hg.pred hB hA Q
  exact (hi.abs.mono' h.measurable.aestronglyMeasurable (ae_of_all _ hd)).mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self)

def low (g : Ω × Point → ℝ) (H : Ω × Point → E) := {z | |g z| ≤ 1}.indicator H

omit [BorelSpace E] [SecondCountableTopology E] in
theorem low_pred (h : Pred F H) (hg : MarkedPredictable F g) : Pred F (low g H) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold Pred at h ⊢
  exact h.indicator (measurableSet_le (Measurable.norm hg) measurable_const)

omit m [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem split_bound (hd : ∀ z, ‖H z‖ ≤ |g z|) (z) :
    ‖low g H z‖ ≤ |g z| ∧ ‖low g H z‖^2 ≤ |g z| ∧
      ‖low g H z‖ₑ^2 ≤ cost (g z) ∧ ‖(H - low g H) z‖ₑ ≤ cost (g z) := by
  have he : ‖H z‖ₑ ≤ ‖g z‖ₑ := by
    rw [← ofReal_norm,Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hd z)
  by_cases hs : |g z| ≤ 1
  · have hv : low g H z = H z := indicator_of_mem hs _
    have hx : ‖H z‖^2 ≤ |g z| := by nlinarith [hd z,norm_nonneg (H z)]
    rw [hv,Pi.sub_apply,hv,sub_self,eNorm_zero]
    refine ⟨hd z,hx,le_min (pow_le_pow_left₀ zero_le he 2) ?_,zero_le⟩
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hx
  · have hv : low g H z = 0 := indicator_of_notMem hs _
    have hn : 1 ≤ ‖g z‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs]
      simpa using ENNReal.ofReal_le_ofReal (le_of_not_ge hs)
    rw [hv,Pi.sub_apply,hv,sub_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),eNorm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact ⟨abs_nonneg _,abs_nonneg _,zero_le,le_min
      (he.trans (by rw [sq]; exact le_mul_of_one_le_right zero_le hn)) he⟩

omit [SecondCountableTopology E] in
theorem low_energy (h : Pred F H) (hg : SimpleWindow a F g)
    (hd : ∀ z, ‖H z‖ ≤ |g z|) (T : ℝ≥0) :
    Integrable (fun z => ‖low g H z‖^2) (Q.prod ((intensity a).restrict (before T))) := by
  obtain ⟨A,hA⟩ := hg.support
  obtain ⟨B,hB⟩ := hg.bounded
  have hj := MarkedPRM.finite_integrable A hg.pred hB hA Q
  refine (hj.abs.mono' ((low_pred h hg.pred).measurable.norm.pow_const
    (2:ℕ)).aestronglyMeasurable ?_).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (split_bound hd z).2.1

end Unified.Local16.Vector
