import L08Compact.SignedWhiteMild14
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut
namespace DotCMCompact.SignedMild
open Unified Unified.Gaussian Unified.Mild Unified.Tail Unified.Theory15.AfterCut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {a d : ℝ≥0 → Ω → ℝ → ℝ}
    {X Y : Paths.Process Ω} {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

theorem source_right (S : Ω → FiniteMeasure (ℝ≥0 × ℝ)) (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun r : ℝ≥0 => sourceTest S (block 0 r (fun _ => 1)) ω)
      (𝓝[>] t) (𝓝 (sourceTest S (block 0 t (fun _ => 1)) ω)) := by
  let G := fun r : ℝ≥0 => block 0 r (fun _ => 1)
  have hm (r : ℝ≥0) : Measurable (G r) := by
    have he : G r = (Prod.fst ⁻¹' Ioc (0:ℝ≥0) r).indicator (fun _ : ℝ≥0 × ℝ => (1:ℝ)) := by
      ext q
      by_cases hq : q.1 ∈ Ioc 0 r <;> simp [G,block,hq]
    rw [he]
    exact measurable_const.indicator (measurable_fst measurableSet_Ioc)
  unfold sourceTest
  change Tendsto (fun r => ∫ z, G r z ∂(S ω).toMeasure) (𝓝[>] t)
    (𝓝 (∫ z, G t z ∂(S ω).toMeasure))
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun r => (hm r).aestronglyMeasurable)
    (.of_forall fun r => ae_of_all _ fun q => ?_) (integrable_const _) ?_
  · exact (norm_indicator_le_norm_self _ _).trans (by simp)
  · filter_upwards with q
    apply tendsto_const_nhds.congr'
    by_cases h0 : (0:ℝ≥0) < q.1
    · by_cases ht : q.1 ≤ t
      · filter_upwards [self_mem_nhdsWithin] with r hr
        simp [G,block,h0,ht,ht.trans (show t < r from hr).le]
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge ht))] with r hr
        simp [G,block,h0,ht,not_le.mpr (show r < q.1 from hr)]
    · filter_upwards with r
      simp [G,block,h0]

open Unified.Clock in
theorem white_mass_fixed (h : WhiteInput W (Tail.window 0 1 a))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hw : WeakWhiteSigned h X Y S) (t : ℝ≥0) (ht : t ≤ 1) :
    ∀ᵐ ω ∂P, pair (X t ω) (fun _ => 1) -
        pair (Y t ω) (fun _ => 1) = h.noise t (fun _ => 1) ω +
          sourceTest S (block 0 t (fun _ => 1)) ω := by
  have ht' := h.noise_limit (f := fun n z => test n z.2) (g := fun _ => 1)
    (fun n => (cutoff_good n).1) (fun n z => cutoff_bound n z.2)
    ⟨measurable_const,1,fun _ => by simp⟩ (fun z => cutoff_tendsto z.2) t
  obtain ⟨k,hk,hu⟩ := ht'.exists_seq_tendsto_ae
  filter_upwards [hc,hc',ae_all_iff.mpr (fun n => hw (test n) (test_smooth n)),hu] with ω hx hy hw' hu'
  have hL := ((pair_cutoff (X t ω)).sub (pair_cutoff (Y t ω))).comp hk.tendsto_atTop
  have hD : Tendsto (fun n : ℕ => ∫ s in Ioc (0:ℝ) (t:ℝ),
      (drift X (test n) ω s - drift Y (test n) ω s)) atTop (𝓝 0) := by
    have hh := (drift_cutoff hx ht).sub (drift_cutoff hy ht)
    rw [sub_self] at hh
    apply hh.congr
    intro n
    rw [integral_sub (drift_integrable hx (test_smooth n) t)
      (drift_integrable hy (test_smooth n) t)]
  have hR := (((hD.comp hk.tendsto_atTop).const_mul (1/2:ℝ)).add hu').add
    ((source_cutoff S ω t).comp hk.tendsto_atTop)
  have he := tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun n => (hw' (k n) t ht).symm))
  simpa only [mul_zero,zero_add] using he

/-- Recover the simultaneous identity, including the terminal time, by the
right continuity of both finite paths, the Gaussian integral and the actual
finite adapted cumulative source. -/
theorem white_mass (h : WhiteInput W (Tail.window 0 1 a))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hw : WeakWhiteSigned h X Y S) :
    ∀ᵐ ω ∂P, ∀ t ≤ (1:ℝ≥0), pair (X t ω) (fun _ => 1) -
      pair (Y t ω) (fun _ => 1) = h.noise t (fun _ => 1) ω +
        sourceTest S (block 0 t (fun _ => 1)) ω := by
  have hcont : Continuous (fun μ : FiniteMeasure ℝ => pair μ (fun _ => 1)) :=
    FiniteMeasure.continuous_integral_of_continuous_of_norm_le 1 continuous_const
      (fun _ => by simp)
  filter_upwards [hc,hc',white_mass_fixed h hc hc' hw 1 le_rfl,
    ae_all_iff.mpr fun n => white_mass_fixed h hc hc' hw (min (denseSeq ℝ≥0 n) 1)
      (min_le_right _ _)] with ω hx hy hend hd t ht
  rcases ht.eq_or_lt with rfl|hlt
  · exact hend
  have hl := ((hx.continuous_comp hcont).isRightContinuous t).sub
    ((hy.continuous_comp hcont).isRightContinuous t)
  have hg : Good (fun _ => 1) := ⟨measurable_const,1,fun _ => by simp⟩
  have hr := (((h.noise_continuous hg ω).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).add
    (source_right S ω t)
  apply tendsto_nhds_unique_of_frequently_eq hl hr
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨v,hv,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (lt_min hv hlt))
  have hn' := lt_min_iff.mp hn.2
  exact ⟨_,hsub ⟨hn.1,hn'.1⟩,by simpa only [Pi.sub_apply,Function.comp_apply,min_eq_left hn'.2.le] using hd n⟩

end DotCMCompact.SignedMild
#print axioms DotCMCompact.SignedMild.white_mass
