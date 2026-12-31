import Actual.Decay
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual
variable {k γ : ℝ}

theorem upper_tendsto (μ : FiniteMeasure ℝ) (hk : 0 < k) (hg : γ < 1) (C : ℝ) (n : ℕ) :
    Tendsto (fun T : ℝ≥0 => ENNReal.ofReal (upper μ k γ C n T)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (2 * (μ.toMeasure.real univ - ∫ x, cutoff n x ∂μ)))) := by
  have hl : Tendsto (fun t : ℝ≥0 => (t:ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨NNReal.continuous_coe.continuousWithinAt,self_mem_nhdsWithin⟩
  have hr (e : ℝ) (he : 0 < e) :
      Tendsto (fun t : ℝ≥0 => (t:ℝ)^e) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,Real.zero_rpow he.ne'] using
      (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.comp (tendsto_nhdsWithin_iff.mp hl).1
  have hd : Tendsto (fun t : ℝ≥0 => fade k γ C t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero,mul_zero,fade] using
      ((hr k hk).add (hr _ (mul_pos hk (sub_pos.mpr hg)))).const_mul C
  have hh := (HeatStart.weak_limit μ (cutoff n).toBoundedContinuousFunction).comp hl
  simpa only [upper,zero_mul,zero_add,Function.comp_def] using!
    ENNReal.tendsto_ofReal ((hd.mul_const ((∫ x, cutoff n x) + μ.toMeasure.real univ)).add
      ((hh.const_sub (μ.toMeasure.real univ)).const_mul 2))

theorem vanish (μ : FiniteMeasure ℝ) (hk : 0 < k) (hg : γ < 1) (C : ℝ)
    {f : ℝ≥0 → ℝ≥0∞}
    (h : ∀ T, 0 < T → ∀ n, f T ≤ ENNReal.ofReal (upper μ k γ C n T)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_of_ge zero_le ha).elim,fun b hb => ?_⟩
  have ht := ENNReal.tendsto_ofReal (((cutoff_initial μ).const_sub
    (μ.toMeasure.real univ)).const_mul 2)
  rw [sub_self,mul_zero,ENNReal.ofReal_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hb)).exists
  filter_upwards [self_mem_nhdsWithin,(upper_tendsto μ hk hg C n).eventually
    (gt_mem_nhds hn)] with t hp ht'
  exact (h t hp n).trans_lt ht'

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem gaussian_tv (h : Gaussian.WeakSolution W γ μ X u) :
    Tendsto (fun T : ℝ≥0 => ∫⁻ ω, variation μ (X T ω) T ∂P) (𝓝[>] 0) (𝓝 0) := by
  have hk : 0 < scaling 2 γ := div_pos (by norm_num) (by linarith [h.admissible.2])
  apply vanish μ hk h.admissible.2 (whiteBound γ 1)
  intro T ht n
  exact variation_upper h.paths.adapted ht (fun x => ((gaussian_terminal h ht).2 x).1)
    (mem_Ici.mpr le_rfl) (le_trans (by norm_num) h.admissible.1) h.admissible.2 ENNReal.toReal_nonneg
    (gaussian_density h ht) n

theorem stable_tv (h : Stable.LocalWeakSolution D γ μ X u) :
    Tendsto (fun T : ℝ≥0 => ∫⁻ ω, variation μ (X T ω) T ∂P) (𝓝[>] 0) (𝓝 0) := by
  have ha := zero_lt_one.trans α.property.1
  have hj : α.val*γ < α.val := by simpa using mul_lt_mul_of_pos_left h.admissible.2 ha
  have hk : 0 < scaling α.val γ := div_pos (by linarith [α.property.2]) (by linarith)
  apply vanish μ hk h.admissible.2 (jumpBound α γ 1)
  intro T ht n
  exact variation_upper h.paths.adapted ht (fun x => ((stable_terminal h ht).2 x).1)
    ⟨le_rfl,α.property.1⟩ ((div_nonneg zero_le_one ha.le).trans h.admissible.1)
    h.admissible.2 ENNReal.toReal_nonneg (stable_density h ht) n

end SHEClosed.Actual
