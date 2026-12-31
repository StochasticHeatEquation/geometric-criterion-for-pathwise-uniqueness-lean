import Unified.Theory03.AtomicGrid

open MeasureTheory Set Filter SheTheorem
open scoped Topology
noncomputable section
namespace Unified.Theory03.Forward

variable {ι : Type*} [Fintype ι] {x : ι → ℝ} {η : FiniteMeasure ℝ}
    {b d k γ c C : ℝ}

variable {l u : ι → ℝ} {ρ D : ℝ}

/-- All cells together, even though their number changes with the lag.
Any real power is allowed in this estimate. -/
theorem occupied_sum_decay (hη : η.toMeasure = ∑ i, Measure.dirac (x i))
    (hρ : 0 < ρ) (hlu : ∀ i, l i < u i)
    (hj : ∀ i, ∀ z ∈ Ioo (l i) (u i), ∀ a, ρ ≤ |x a-z|)
    (hD : 0 ≤ D) (R p : ℝ) :
    Tendsto (fun b : ℝ => ∑ i, ∑ j, D * b^p *
      gapPair η b (gapWindow (l i) (u i) R b j)) (𝓝[>] 0) (𝓝 0) := by
  have h (i : ι) : Tendsto (fun b : ℝ => ∑ j, D * b^p *
      gapPair η b (gapWindow (l i) (u i) R b j)) (𝓝[>] 0) (𝓝 0) := by
    have ha : ∀ᶠ b in 𝓝[>] (0:ℝ),
        0 ≤ ∑ j, D * b^p * gapPair η b (gapWindow (l i) (u i) R b j) ∧
        ∑ j, D * b^p * gapPair η b (gapWindow (l i) (u i) R b j) ≤
          gapEnvelope (Fintype.card ι) (1+(u i-l i)) D (ρ/2) p b := by
      filter_upwards [self_mem_nhdsWithin, enlarged_gap hρ (4*R) hj] with b hb hd
      exact cover_bound hη hb (half_pos hρ) hD p _ (gap_count_le hb (hlu i))
        (fun j y hy => hd i y (gap_enlarged_cell hb (hlu i) R j y hy))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (envelope_decay _ _ _ (half_pos hρ) _) (ha.mono fun _ t => t.1) (ha.mono fun _ t => t.2)
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ (fun i _ => h i))

/-- The physical target at time 1-b. C,c are the pointwise descent constants,
D,R are the survival constants. All four are fixed before b is chosen.
The two errors are added for each pair before summing over the sites. -/
theorem atomic_gap_decay (hη : η.toMeasure = ∑ i, Measure.dirac (x i))
    (hρ : 0 < ρ) (hlu : ∀ i, l i < u i)
    (hj : ∀ i, ∀ z ∈ Ioo (l i) (u i), ∀ a, ρ ≤ |x a-z|)
    (hk : 0 < k) (hg : γ < 1) (hc : 0 < c) (C : ℝ) (hD : 0 ≤ D) (R : ℝ) :
    (∀ i, Tendsto (fun b : ℝ => HeatStart.evolve η b (x i) / b^k) (𝓝[>] 0) atTop) ∧
    Tendsto (fun b : ℝ => ∑ i,
      (C * Real.exp (-c * (HeatStart.evolve η b (x i) / b^k) ^ (1-γ)) +
        ∑ j, D * b^(-k-1/2) * gapPair η b (gapWindow (l i) (u i) R b j)))
      (𝓝[>] 0) (𝓝 0) ∧
    ∃ b ∈ Ioo (0:ℝ) (1/16),
      (∀ i, 0 < HeatStart.evolve η b (x i)) ∧
      (∀ i j, ∀ y ∈ gapWindow (l i) (u i) R b j, ∀ a, ρ/2 ≤ |x a-y|) ∧
      ∑ i, (C * Real.exp (-c * (HeatStart.evolve η b (x i) / b^k) ^ (1-γ)) +
        ∑ j, D * b^(-k-1/2) * gapPair η b (gapWindow (l i) (u i) R b j)) < 1/4 := by
  have ht : Tendsto (fun b : ℝ => ∑ i,
      (C * Real.exp (-c * (HeatStart.evolve η b (x i) / b^k) ^ (1-γ)) +
        ∑ j, D * b^(-k-1/2) * gapPair η b (gapWindow (l i) (u i) R b j)))
      (𝓝[>] 0) (𝓝 0) := by
    simp only [Finset.sum_add_distrib]
    simpa only [add_zero] using (atom_zero_sum hη hk hg hc C).add
      (occupied_sum_decay hη hρ hlu hj hD R (-k-1/2))
  refine ⟨atom_ratio hη hk, ht, ?_⟩
  have hm := ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  have hb : Ioo (0:ℝ) (1/16) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨b,hb',hd,he⟩ := ((show ∀ᶠ b in 𝓝[>] (0:ℝ), b ∈ Ioo (0:ℝ) (1/16) from hb).and
    ((enlarged_gap hρ (4*R) hj).and hm)).exists
  exact ⟨b,hb', fun i => (heatKernel_pos hb'.1 0).trans_le (atom_self hη b i),
    fun i j y hy => hd i y (gap_enlarged_cell hb'.1 (hlu i) R j y hy),he⟩

#check occupied_sum_decay
#print axioms occupied_sum_decay
#check atomic_gap_decay
#print axioms atomic_gap_decay
end Unified.Theory03.Forward
