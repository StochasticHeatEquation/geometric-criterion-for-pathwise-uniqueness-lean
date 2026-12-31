import GrowthOriginal15

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open Unified.Local17.Physical (powerIndex)
open Unified.ManyLog (LogGain)
open scoped NNReal ENNReal
namespace SHEUnified.DC30.Growth15
universe v
variable {α γ ρ c C H ε : ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {d : ℝ}

/-- Closed barriers can be tested at rational times from the right.
    The terminal endpoint itself is also tested, even when it is irrational. -/
theorem dense_check {h U : ℝ} (hh : 0 < h)
    {M : ℝ → ℝ} (rc : ∀ t ∈ Set.Icc 0 (1-h), Tendsto M (𝓝[>] t) (𝓝 (M t)))
    (bounds : ∀ t ∈ Set.Icc 0 (1-h) ∩ insert (1-h) (Set.range ((↑) : ℚ → ℝ)),
      U⁻¹ * (h+t)^H ≤ M t ∧ M t ≤ U) :
    ∀ t ∈ Set.Icc 0 (1-h), U⁻¹ * (h+t)^H ≤ M t ∧ M t ≤ U := by
  intro t ht
  rcases ht.2.eq_or_lt with e | hlt
  · exact bounds t ⟨ht,Or.inl e⟩
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun s : ℝ => U⁻¹ * (h+s)^H) (𝓝[>] t) (𝓝 (U⁻¹ * (h+t)^H)) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add hi).rpow_const
      (Or.inl (add_pos_of_pos_of_nonneg hh ht.1).ne'))
  have ev : ∀ᶠ s : ℝ in 𝓝[>] t, s < 1-h := hi.eventually_lt_const hlt
  by_contra hn
  have fail : ∀ᶠ s : ℝ in 𝓝[>] t, ¬(U⁻¹ * (h+s)^H ≤ M s ∧ M s ≤ U) := by
    rcases not_and_or.mp hn with h | h
    · filter_upwards [(rc t ht).eventually_lt hl (lt_of_not_ge h)] with s hs
      exact fun a => hs.not_ge a.1
    · filter_upwards [(rc t ht).eventually_const_lt (lt_of_not_ge h)] with s hs
      exact fun a => hs.not_ge a.2
  obtain ⟨b,hb,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ev.and fail)
  obtain ⟨q,hqt,hqb⟩ := exists_rat_btwn (show t < b from hb)
  have hq := sub (show (q:ℝ) ∈ Set.Ioo t b from ⟨hqt,hqb⟩)
  exact hq.2 (bounds q ⟨⟨ht.1.trans hqt.le,hq.1.le⟩,Or.inr ⟨q,rfl⟩⟩)

theorem time_right {t : ℝ} (ht : 0 ≤ t) :
    Tendsto Real.toNNReal (𝓝[>] t) (𝓝[>] t.toNNReal) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : Continuous Real.toNNReal := by fun_prop
    exact h.continuousAt.continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have e : t < s := hs
    change t.toNNReal < s.toNNReal
    apply NNReal.coe_lt_coe.mp
    rw [Real.coe_toNNReal _ ht,Real.coe_toNNReal _ (ht.trans e.le)]
    exact e

theorem event_at_two [F.IsComplete P] (l : Likelihood P F X Y d)
    {h : ℝ} (hh : 0 < h) (U H : ℝ) :
    MeasurableSet[F 2] {w | ∀ t ∈ Set.Icc 0 (1-h),
      U⁻¹ * (h+t)^H ≤ massDifference X Y w t.toNNReal ∧
        massDifference X Y w t.toNNReal ≤ U} := by
  let I := Set.Icc 0 (1-h)
  let S := I ∩ insert (1-h) (Set.range ((↑) : ℚ → ℝ))
  let B (t : ℝ) := {w | U⁻¹ * (h+t)^H ≤ massDifference X Y w t.toNNReal ∧
    massDifference X Y w t.toNNReal ≤ U}
  let D := ⋂ t ∈ S, B t
  let E := {w | ∀ t ∈ I, w ∈ B t}
  have lt2 (t : ℝ) (ht : t ∈ I) : t.toNNReal ≤ 2 := by
    have ht' : t ≤ 1-h := ht.2
    exact NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ ht.1,NNReal.coe_ofNat]; linarith)
  have ms : S.Countable :=
    ((Set.countable_range ((↑) : ℚ → ℝ)).insert (1-h)).mono Set.inter_subset_right
  have md : MeasurableSet[F 2] D := by
    apply MeasurableSet.biInter ms
    intro t ht
    have hm : Measurable[F 2] (fun w => massDifference X Y w t.toNNReal) := by
      have ha := ((l.mart.1 t.toNNReal).mono (F.mono (lt2 t ht.1))).measurable.mul_const d
      simpa only [ratioTwo,min_eq_left (lt2 t ht.1),ratio,div_mul_cancel₀ _ l.pos.ne'] using ha
    exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have sub : E ⊆ D := by
    intro w hw
    exact Set.mem_iInter₂.mpr (fun t ht => hw t ht.1)
  have hn : P (D \ E) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp l.rc)
    rintro w ⟨hD,hE⟩ hw
    apply hE
    refine dense_check (M := fun t => massDifference X Y w t.toNNReal)
      (H:=H) (U:=U) hh ?_ (fun t ht => Set.mem_iInter₂.mp hD t ht)
    intro t ht
    have hc := ((hw t.toNNReal).comp (time_right ht.1)).mul_const d
    have ht' : t ≤ 1-h := ht.2
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hb : ∀ᶠ s : ℝ in 𝓝[>] t, s < 2 := hi.eventually_lt_const (by linarith)
    simp only [ratioTwo,ratio,Function.comp_def,div_mul_cancel₀ _ l.pos.ne',
      min_eq_left (lt2 t ht)] at hc
    refine hc.congr' ?_
    filter_upwards [hb] with s hs
    have h2 : s.toNNReal ≤ 2 := by
      simpa only [Real.toNNReal_ofNat] using Real.toNNReal_le_toNNReal hs.le
    rw [min_eq_left h2]
  have hd : MeasurableSet[F 2] (D \ E) :=
    Filtration.IsComplete.measurableSet_of_null (𝓕:=F) hn 2
  have eq : D \ (D \ E) = E := by exact Set.sdiff_sdiff_cancel_left sub
  exact (md.diff hd).congr eq

end SHEUnified.DC30.Growth15
end
