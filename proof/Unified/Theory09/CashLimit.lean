import Unified.Theory09.FactorPath

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {M Q B : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {K : ℝ}

theorem cash_limit [F.IsComplete P] (hq : Martingale Q F P) (hb : StronglyAdapted F B)
    (hB : ∀ s, MemLp (B s) 2 P) (hQ : ∀ s, MemLp (Q s) 2 P) (hz : M 0 = 0)
    (hlim : ∀ s t : ℝ≥0, s ≤ t → ∀ᵐ ω ∂P,
      Tendsto (fun n => cells (cashCell B Q) n s t ω) atTop (𝓝 (M t ω - M s ω)) ∧
      ∀ n, |cells (cashCell B Q) n s t ω| ≤ K) :
    Martingale M F P := by
  have hm (t : ℝ≥0) : StronglyMeasurable[F t] (M t) := by
    apply adapted_limit (P := P) (g := fun n => cells (cashCell B Q) n 0 t)
    · intro n
      exact (cash_cell hq hb hB hQ (NNReal.coe_nonneg t) n).1.mono
        (F.mono (Real.toNNReal_le_iff_le_coe.mpr le_rfl))
    · filter_upwards [hlim 0 t bot_le] with ω h
      simpa [hz] using h.1
  have hi (t : ℝ≥0) : Integrable (M t) P := by
    apply Integrable.of_bound ((hm t).mono (F.le t)).aestronglyMeasurable K
    filter_upwards [hlim 0 t bot_le] with ω h
    rw [Real.norm_eq_abs]
    simpa [hz] using le_of_tendsto h.1.abs (.of_forall h.2)
  refine ⟨hm,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (hm s).aestronglyMeasurable).symm
  intro A hA _
  have hc := cash_cell hq hb hB hQ (NNReal.coe_le_coe.mpr hst)
  have he : Tendsto (fun n => ∫ ω in A, cells (cashCell B Q) n s t ω ∂P) atTop
      (𝓝 (∫ ω in A, M t ω - M s ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K)
      (fun n => (hc n).2.1.aestronglyMeasurable.restrict) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_of_ae (hlim _ _ hst)] with ω h
      rw [Real.norm_eq_abs]
      exact h.2 n
    · exact (ae_restrict_of_ae (hlim _ _ hst)).mono fun _ h => h.1
  have h0 : (∫ ω in A, M t ω - M s ω ∂P) = 0 :=
    tendsto_nhds_unique he (tendsto_const_nhds.congr' (.of_forall fun n =>
      ((hc n).2.2 A (by rw [Real.toNNReal_coe]; exact hA)).symm))
  rw [integral_sub (hi t).integrableOn (hi s).integrableOn] at h0
  exact (sub_eq_zero.mp h0).symm

end Unified.Theory09
