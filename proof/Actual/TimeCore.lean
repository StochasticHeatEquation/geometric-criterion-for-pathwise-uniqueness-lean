import Actual.WeightedTiles
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace

def timeCore (A : NoiseSet) : Set Plane :=
  {z | (∃ a ∈ A.carrier, a.1 < z.1) ∧ ∃ b ∈ A.carrier, z.1 < b.1}

theorem core_open (A : NoiseSet) : IsOpen (timeCore A) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨⟨a,ha,h⟩,b,hb,k⟩
  have hu := continuous_fst.continuousAt (x:=z)
  filter_upwards [hu.eventually (lt_mem_nhds h),hu.eventually (gt_mem_nhds k)] with y hy hy'
  exact ⟨⟨a,ha,hy⟩,b,hb,hy'⟩

theorem no_time_atom (t : ℝ) :
    ∀ᵐ x : Plane ∂volume, x.1 ≠ t := by
  rw [ae_iff]
  have he : {x : Plane | ¬ x.1 ≠ t} = {t} ×ˢ univ := by ext; simp
  rw [he,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_singleton,zero_mul]

theorem core_ae (A : NoiseSet) :
    A.carrier ∩ timeCore A =ᵐ[volume] A.carrier := by
  have low : ∀ᵐ x : Plane ∂volume, x ∈ A.carrier → ∃ a ∈ A.carrier, a.1 < x.1 := by
    by_cases h : ∃ a ∈ A.carrier, ∀ y ∈ A.carrier, a.1 ≤ y.1
    · obtain ⟨a,ha,h⟩ := h
      filter_upwards [no_time_atom a.1] with x hx
      exact fun hu => ⟨a,ha,(h x hu).lt_of_ne hx.symm⟩
    push Not at h
    exact ae_of_all _ h
  have high : ∀ᵐ x : Plane ∂volume, x ∈ A.carrier → ∃ b ∈ A.carrier, x.1 < b.1 := by
    by_cases h : ∃ b ∈ A.carrier, ∀ y ∈ A.carrier, y.1 ≤ b.1
    · obtain ⟨b,hb,h⟩ := h
      filter_upwards [no_time_atom b.1] with x hx
      exact fun hu => ⟨b,hb,(h x hu).lt_of_ne hx⟩
    push Not at h
    exact ae_of_all _ h
  filter_upwards [low,high] with x hx hy
  exact ⟨fun h => h.1,fun h => ⟨h,hx h,hy h⟩⟩

theorem sandwich (A : NoiseSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ K U : Set Plane, IsCompact K ∧ IsOpen U ∧ volume U ≠ ∞ ∧
      K ⊆ A.carrier ∧ K ⊆ U ∧ U ⊆ timeCore A ∧
      volume.real A.carrier - volume.real K < ε ∧ volume.real U - volume.real K < 2*ε := by
  let B := A.carrier ∩ timeCore A
  have hb : MeasurableSet B := A.measurable.inter (core_open A).measurableSet
  have hf : volume B ≠ ∞ := ne_top_of_le_ne_top A.finiteVolume (measure_mono inter_subset_left)
  have hp := (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨K,hK,hc,hk⟩ := hb.exists_isCompact_sdiff_lt hf hp
  obtain ⟨V,hV,ho,hv,hU⟩ := hb.exists_isOpen_sdiff_lt hf hp
  have hl : volume.real (B \ K) < ε :=
    (ENNReal.toReal_lt_toReal hk.ne_top ENNReal.ofReal_ne_top).mpr hk |>.trans_eq (ENNReal.toReal_ofReal hε.le)
  have hm : volume.real (V \ B) < ε :=
    (ENNReal.toReal_lt_toReal hU.ne_top ENNReal.ofReal_ne_top).mpr hU |>.trans_eq (ENNReal.toReal_ofReal hε.le)
  rw [measureReal_sdiff hK hc.measurableSet hf] at hl
  rw [measureReal_sdiff hV hb hv.ne] at hm
  refine ⟨K,V ∩ timeCore A,hc,ho.inter (core_open A),
    ne_top_of_le_ne_top hv.ne (measure_mono inter_subset_left),hK.trans inter_subset_left,
    fun x hx => ⟨hV (hK hx),(hK hx).2⟩,inter_subset_right,?_,?_⟩
  · rw [← measureReal_congr (core_ae A)]
    exact hl
  have hh := measureReal_mono (show V ∩ timeCore A ⊆ V from inter_subset_left) hv.ne
  linarith

end SHEClosed.Actual.Tight
