import Unified.DotTakeover.G04Laplace.G04ZeroCommonR6
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
namespace G04.Dual.Grid

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE}
    {u : Paths.Field Ω} {v : Paths.Field E} {σ : E → WithTop ℝ≥0}
    {R T : ℝ≥0} {B : Set Ω} {α j : ℝ}

theorem live_time_swap (hs : IsStoppingTime G σ) (g : E × ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ζ, if (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ then g (ζ,s) else 0 ∂Q) =
      ∫⁻ ζ, ∫⁻ s in Ioc (0:ℝ) (endTime T σ ζ:ℝ), g (ζ,s) ∂volume ∂Q := by
  let U : Set (E × ℝ) := {z | 0 < z.2 ∧ (z.2.toNNReal:WithTop ℝ≥0) ≤ σ z.1}
  have hU : MeasurableSet U := by
    have hm : Measurable (fun z : E × ℝ => (z.2.toNNReal,z.1)) :=
      measurable_snd.real_toNNReal.prodMk measurable_fst
    have hh := (predictable_le_ambient G) _ (predictable_stochasticInterval hs)
    convert hm hh using 1
    ext z
    exact (Real.toNNReal_pos).symm.and Iff.rfl
  have he : (∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ζ, if (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ then g (ζ,s) else 0 ∂Q) =
      ∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ζ, U.indicator g (ζ,s) ∂Q := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    apply lintegral_congr
    intro ζ
    by_cases h : (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ
    · rw [if_pos h,indicator_of_mem (show (ζ,s) ∈ U from ⟨hs'.1,h⟩)]
    · rw [if_neg h,indicator_of_notMem (show (ζ,s) ∉ U from fun h' => h h'.2)]
  rw [he,lintegral_lintegral_swap (μ:=volume.restrict (Ioc (0:ℝ) (T:ℝ))) (ν:=Q)
    (f:=fun s ζ => U.indicator g (ζ,s)) ((hg.indicator hU).comp measurable_swap).aemeasurable]
  apply lintegral_congr
  intro ζ
  have hdomain : (Ioc (0:ℝ) (T:ℝ) ∩ {s | (ζ,s) ∈ U}) = Ioc (0:ℝ) (endTime T σ ζ:ℝ) := by
    ext s
    change (0 < s ∧ s ≤ (T:ℝ)) ∧ (0 < s ∧ (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ) ↔
      0 < s ∧ s ≤ (endTime T σ ζ:ℝ)
    constructor
    · rintro ⟨⟨hp,hpt⟩,hh,hl⟩
      exact ⟨hp,Real.toNNReal_le_iff_le_coe.mp (live_endTime (Real.toNNReal_le_iff_le_coe.mpr hpt) ζ hl)⟩
    · rintro ⟨hp,he⟩
      have h := Real.toNNReal_le_iff_le_coe.mpr he
      exact ⟨⟨hp,he.trans (NNReal.coe_le_coe.mpr (min_le_left _ _))⟩,hp,
        (WithTop.coe_le_coe.mpr h).trans (endTime_le_stop ζ)⟩
  have hm : MeasurableSet {s | (ζ,s) ∈ U} := measurable_prodMk_left hU
  have hread : (∫⁻ s in Ioc (0:ℝ) (T:ℝ), U.indicator g (ζ,s)) =
      ∫⁻ s in Ioc (0:ℝ) (endTime T σ ζ:ℝ), g (ζ,s) := by
    have he (s : ℝ) : U.indicator g (ζ,s) = {s | (ζ,s) ∈ U}.indicator (fun s => g (ζ,s)) s := by
      by_cases h : (ζ,s) ∈ U
      · have h' : s ∈ {s | (ζ,s) ∈ U} := h
        rw [indicator_of_mem h,indicator_of_mem h']
      · have h' : s ∉ {s | (ζ,s) ∈ U} := h
        rw [indicator_of_notMem h,indicator_of_notMem h']
    simp_rw [he]
    rw [lintegral_indicator hm,Measure.restrict_restrict hm,inter_comm,hdomain]
  exact hread
theorem zeroForward_outer_swap_live (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField G.predictable v) (hs : IsStoppingTime G σ) :
    zeroForwardPhysical P Q B u v σ R T α j =
      ∫⁻ ζ, ∫⁻ s in Ioc (0:ℝ) (endTime T σ ζ:ℝ), zeroForwardRead P B u ((R:ℝ)-s).toNNReal (fun x => (v s.toNNReal ζ x:ℝ)) α j ∂volume ∂Q :=
by
  let g (z : E × ℝ) := zeroForwardRead P B u ((R:ℝ)-z.2).toNNReal
      (fun x => (v z.2.toNNReal z.1 x:ℝ)) α j
  have hg : Measurable g := zeroForwardRead_joint_meas (P:=P) (B:=B) (R:=R) (α:=α) (j:=j) hu hv
  change (∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ ζ, if (s.toNNReal:WithTop ℝ≥0) ≤ σ ζ then g (ζ,s) else 0 ∂Q) =
    ∫⁻ ζ, ∫⁻ s in Ioc (0:ℝ) (endTime T σ ζ:ℝ), g (ζ,s) ∂volume ∂Q
  exact live_time_swap (Q:=Q) (T:=T) hs g hg

theorem occ_read_iterated (hv : Paths.PredictableField G.predictable v) (ζ : E)
    (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ p, g p ∂occ α v σ T ζ) =
    ∫⁻ s in Ioc (0:ℝ) (endTime T σ ζ:ℝ), ∫⁻ x, ENNReal.ofReal ((v s.toNNReal ζ x:ℝ)^α)*g (s,x) := by
  let f (p : ℝ × ℝ) := ENNReal.ofReal ((v p.1.toNNReal ζ p.2:ℝ)^α)
  have hf : Measurable f := ((physical_field_meas hv ζ).pow_const _).ennreal_ofReal
  have he : occ α v σ T ζ = ((volume.restrict (Ioc (0:ℝ) (endTime T σ ζ:ℝ))).prod volume).withDensity f := by
    unfold occ f
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [he,lintegral_withDensity_eq_lintegral_mul _ hf hg]
  exact lintegral_prod _ (hf.mul hg).aemeasurable


theorem zeroForward_occ_read (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField G.predictable v) (hs : IsStoppingTime G σ) :
    zeroForwardPhysical P Q B u v σ R T α j =
      ∫⁻ ζ, ∫⁻ p, physicalUncutRead P B u v R j ζ p ∂occ α v σ T ζ ∂Q := by
  rw [zeroForward_outer_swap_live hu hv hs]
  apply lintegral_congr
  intro ζ
  have hg : Measurable (physicalUncutRead P B u v R j ζ) :=
by
    exact @Measurable.comp _ _ _ _ _ _ (fun z : E × (ℝ × ℝ) => physicalUncutRead P B u v R j z.1 z.2)
      (fun p : ℝ × ℝ => (ζ,p)) (physicalUncutRead_meas hu hv) measurable_prodMk_left
  rw [occ_read_iterated hv ζ _ hg]
  apply lintegral_congr
  intro s
  exact zeroForwardRead_spatial hu hv ζ s

end G04.Dual.Grid
#print axioms G04.Dual.Grid.live_time_swap
#print axioms G04.Dual.Grid.zeroForward_outer_swap_live
#print axioms G04.Dual.Grid.occ_read_iterated
#print axioms G04.Dual.Grid.zeroForward_occ_read
