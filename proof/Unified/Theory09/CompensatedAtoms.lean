import Unified.Theory09.ProjectionBand
import Unified.Theory09.StoppedCoord

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {σ : Ω → WithTop ℝ≥0} {g f : Ω × Point → ℝ}


theorem jump_limit {t T : ℝ≥0} (ht : 0 < t) (hT : t ≤ T)
    {M : ℕ → ℝ≥0 → ℝ} {I : ℝ≥0 → ℝ} {U : ℕ → ℝ} {v : ℝ}
    (hu : ∀ᶠ n in atTop, ∀ s ≤ T, |M n s - I s| ≤ (1/2:ℝ)^n)
    (hm : ∀ n, Tendsto (M n) (𝓝[<] t) (𝓝 (U n)))
    (hi : Tendsto I (𝓝[<] t) (𝓝 v)) :
    Tendsto (fun n => M n t - U n) atTop (𝓝 (I t - v)) := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h₁ : Tendsto (fun n => M n t) atTop (𝓝 (I t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (hu.mono fun _ h => by rw [Real.dist_eq]; exact h _ hT) hz
  have h₂ : Tendsto U atTop (𝓝 v) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hz
    filter_upwards [hu] with n hn
    rw [Real.dist_eq]
    apply le_of_tendsto ((hm n).sub hi).abs
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hn s ((show s < t from hs).le.trans hT)
  exact h₁.sub h₂

variable [F.IsComplete P]

/-- Identify jumps of the actual integral from the canonical convergence
on the original space. This includes large atoms. -/
theorem compensated_atoms {I : ℝ≥0 → Ω → ℝ} (h : Compensated D f I)
    (hc : ∀ ω, IsCadlag (fun t => I t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂D.N ω, p.1 ≤ T →
      I p.1 ω - Function.leftLim (fun t => I t ω) p.1 = f (ω,p) := by
  let v := trunc (exhaustion a) Nat.cast f
  have hv : Approx a F f v := canonical h.predictable a
  obtain ⟨j,hj,hu⟩ := ucp_subsequence (P := P) (T := T)
    (f := fun n => D.value (v n)) (g := I) ((D.canonical_iff f I).mpr h.isIntegral T)
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [hu,hz,sample_simple D,ae_all_iff.mpr fun n =>
    band_sections D (hv.finite (j n))] with ω hw hz' hs hi
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz',ae_all_iff.mpr fun n =>
    raw_jump_ae hs (hi n).1 (hi n).2] with p hp he
  intro hT
  have ht : 0 < p.1 := lt_of_le_of_ne bot_le (Ne.symm hp)
  have hl := jump_limit ht hT (M := fun n t => D.value (v (j n)) t ω)
    (I := fun t => I t ω) (U := fun n => rawPast a (D.N ω) (fun q => v (j n) (ω,q)) p.1)
    hw (fun n => rawPast_limit (hi n).1 (hi n).2 _) ((hc ω).tendsto_nhdsLT_leftLim p.1)
  exact tendsto_nhds_unique hl (((hv.lim (ω,p)).comp hj.tendsto_atTop).congr'
    (.of_forall fun n => (he n).symm))

end Unified.Theory09
