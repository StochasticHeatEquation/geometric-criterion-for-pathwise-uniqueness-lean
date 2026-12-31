import Unified.BridgeLimit

open MeasureTheory Filter TopologicalSpace Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Stable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Equality at each deterministic time lifts to equality at all times on
one event by countably many reads and right continuity. -/
theorem cadlag_indistinguishable {I J : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => I t ω))
    (hd : ∀ᵐ ω ∂P, IsCadlag (fun t => J t ω)) (he : ∀ t, I t =ᵐ[P] J t) :
    ∀ᵐ ω ∂P, ∀ t, I t ω = J t ω := by
  filter_upwards [hc,hd,ae_all_iff.mpr (fun n => he (denseSeq ℝ≥0 n))] with ω hI hJ hω t
  apply tendsto_nhds_unique_of_frequently_eq (hI.isRightContinuous t) (hJ.isRightContinuous t)
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (show t < u from hu))
  exact ⟨_, hsub hn,hω n⟩

/-- Transfer UCP convergence using the diagonal of the cross-sequence estimate. -/
theorem ucp_transfer {M N : ℕ → ℝ≥0 → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (h : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun nm : ℕ × ℕ =>
      P {ω | ∃ t ≤ T, ε < |M nm.1 t ω - N nm.2 t ω|}) atTop (𝓝 0))
    (hi : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n =>
      P {ω | ∃ t ≤ T, ε < |N n t ω - I t ω|}) atTop (𝓝 0)) :
    ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto (fun n =>
      P {ω | ∃ t ≤ T, ε < |M n t ω - I t ω|}) atTop (𝓝 0) := by
  intro T ε hε
  have hdiag : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_id.prodMk tendsto_id
  have hsum := ((h T _ (half_pos hε)).comp hdiag).add (hi T _ (half_pos hε))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) ?_
  intro n
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨t,ht,he⟩
  by_cases he' : ε/2 < |M n t ω - N n t ω|
  · exact Or.inl ⟨t,ht,he'⟩
  · exact Or.inr ⟨t,ht,by linarith [abs_sub_le (M n t ω) (N n t ω) (I t ω)]⟩

end Unified.Stable
