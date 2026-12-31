import Unified.Theory12.BandField

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {H K B : ℝ≥0 → Ω → ℝ → ℝ} {W : WhiteNoise P F}
    {τ : Ω → WithTop ℝ≥0} {a b : ℝ≥0} {X Y Z : ℝ≥0 → Ω → ℝ}

variable {D : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {C : ℝ} {A : Set ℝ}

theorem strip_mem (h : SiteDiff D H K C A) (T : ℝ≥0) (k : ℕ)
    (hp : PredictableField F (strip D H K k)) :
    MemLp (zeroExtendField (timeWindow 0 T (strip D H K k))) 2 (planeNoise P) := by
  refine (tube_mem P h.meas h.finite T C).mono
    (hp.timeWindow 0 T).measurable_zeroExtend.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simpa only [Real.norm_eq_abs] using tube_bound h T z k

theorem strip_lim (P : Measure Ω) [IsProbabilityMeasure P] (h : SiteDiff D H K C A)
    (T : ℝ≥0) (hp : ∀ k, PredictableField F (strip D H K k)) :
    Tendsto (fun k => ∫ z, zeroExtendField (timeWindow 0 T (strip D H K k)) z ^ 2 ∂planeNoise P)
      atTop (𝓝 0) := by
  have hm := tube_mem P h.meas h.finite T C
  rw [← integral_zero (μ := planeNoise P) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence
    (fun z => (tube T A Ω).indicator (fun _ => C) z ^ 2)
    (fun k => (strip_mem h T k (hp k) (P := P)).integrable_sq.1)
    hm.integrable_sq (fun k => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (tube_bound h T z k) 2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [strip_zero h z.1.toNNReal z.2.1 z.2.2] with k hk
    simp [zeroExtendField,timeWindow,hk]

variable [F.IsComplete P]

theorem band_mart (W : WhiteNoise P F) (h : SiteDiff D H K C A)
    (T : ℝ≥0) (hp : ∀ k, PredictableField F (strip D H K k)) :
    ∃ Z : ℕ → ℝ≥0 → Ω → ℝ, (∀ k, Martingale (Z k) F P) ∧
      (∀ k t, MemLp (Z k t) 2 P) ∧
      (∀ k ω, Continuous (fun t => Z k t ω)) ∧
      (∀ k t, Z k t =ᵐ[P] integralUpTo W ((hp k).timeWindow 0 T) (strip_mem h T k (hp k)) t) ∧
      Tendsto (fun k => ∫ ω, Z k T ω ^ 2 ∂P) atTop (𝓝 0) := by
  choose Z hm ha hc using fun k => exists_continuous_integral_martingale W
    ((hp k).timeWindow 0 T) (strip_mem h T k (hp k))
  have hz (k t) := (ha k t).trans (integralProcess_ae W _ _ t).symm
  refine ⟨Z,hm,fun k t => (Lp.memLp _).ae_eq (hz k t).symm,hc,hz,?_⟩
  apply (strip_lim P h T hp).congr
  intro k
  have hi := strip_mem (P := P) h T k (hp k)
  have he : Reads W (Z k T) (zeroExtendField (timeWindow 0 T (strip D H K k))) := by
    refine reads_congr (reads_predictable (((hp k).timeWindow 0 T).timeWindow 0 T)
      (timeWindow_memLp hi 0 T)) (hz k T) (ae_of_all _ fun z => ?_)
    simp only [zeroExtendField,timeWindow]
    split_ifs <;> rfl
  exact (reads_second he).2.symm

end Unified.Theory12
