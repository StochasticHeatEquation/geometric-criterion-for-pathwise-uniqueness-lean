import Unified.Local16.VectorAdapt

/-! Extension of BridgeLimitPath.cadlag_of_uniform to Banach spaces,
followed by the original-filtration modification on a single null set. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Vector

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- Uniform convergence on every compact time interval preserves càdlàg paths. -/
theorem cadlag_of_uniform {f : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E}
    (hc : ∀ n, IsCadlag (f n)) (hu : ∀ T, TendstoUniformlyOn f g atTop (Iic T)) :
    IsCadlag g := by
  constructor
  · intro t
    have ht : Iic (t+1) ∈ 𝓝 t := Iic_mem_nhds (by simp)
    have h := (hu (t+1)).tendstoUniformlyOnFilter.mono_right
      (show 𝓝[>] t ≤ 𝓟 (Iic (t+1)) from nhdsWithin_le_nhds.trans (le_principal_iff.mpr ht))
    exact h.tendsto_of_eventually_tendsto (.of_forall fun n => (hc n).isRightContinuous t)
      ((hu t).tendsto_at (mem_Iic.mpr le_rfl))
  · intro t
    rcases eq_or_neBot (𝓝[<] t) with hzero|hne
    · exact ⟨0,by simp [hzero]⟩
    choose L hL using fun n => (hc n).tendsto_nhdsLT t
    have ht : Iic t ∈ 𝓝[<] t := mem_of_superset self_mem_nhdsWithin Iio_subset_Iic_self
    have hC : CauchySeq L := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp (hu t).uniformCauchySeqOn
        (ε/2) (half_pos hε)
      refine ⟨N,fun m hm n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
      apply le_of_tendsto ((hL m).dist (hL n))
      filter_upwards [ht] with x hx using (hN m hm n hn x hx).le
    obtain ⟨l,hl⟩ := cauchySeq_tendsto_of_complete hC
    have h := (hu t).tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr ht)
    exact ⟨l,h.tendsto_of_eventually_tendsto (.of_forall hL) hl⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  [MeasurableSpace E] [BorelSpace E]
  {T : ℝ≥0} {X : ℕ → ℝ≥0 → Ω → E} {J : ℝ≥0 → Ω → E}

theorem version (P : Measure Ω) [F.IsComplete P]
    (had : ∀ n, Adapted F (fun t => X n (min t T)))
    (hc : ∀ n, ∀ᵐ ω ∂P, IsCadlag (fun t => X n (min t T) ω))
    (hu : ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t => X n t ω) (fun t => J t ω) atTop (Iic T)) :
    ∃ L : ℝ≥0 → Ω → E, Adapted F L ∧ (∀ ω, IsCadlag (fun t => L t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, L t ω = J t ω := by
  classical
  let S := {ω | (∀ n, IsCadlag (fun t => X n (min t T) ω)) ∧
    TendstoUniformlyOn (fun n t => X n t ω) (fun t => J t ω) atTop (Iic T)}
  have hs : ∀ᵐ ω ∂P, ω ∈ S := (ae_all_iff.mpr hc).and hu
  let L := fun t => S.indicator (J (min t T))
  refine ⟨L,?_,?_,?_⟩
  · intro t
    refine Control.adapted_limit P (fun n => had n t) ?_
    filter_upwards [hs] with ω hw
    simp only [L,indicator_of_mem hw]
    exact hw.2.tendsto_at (mem_Iic.mpr (min_le_right t T))
  · intro ω
    by_cases hw : ω ∈ S
    · simp only [L,indicator_of_mem hw]
      refine cadlag_of_uniform hw.1 (fun t => ?_)
      exact (hw.2.comp (fun s => min s T)).mono (fun s _ => mem_Iic.mpr (min_le_right s T))
    · simp only [L,indicator_of_notMem hw]
      exact IsCadlag.const
  · filter_upwards [hs] with ω hw t ht
    simp [L,hw,min_eq_left ht]

end Unified.Local16.Vector
