import Unified.Theory11.Sections
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section
open MeasureTheory Filter Set Unified.Stable Unified.Stable.MarkedPRM
open scoped Interval NNReal ENNReal Topology
namespace Unified.Theory11

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {D : Finset ℤ} {P : Model D}
    {N : MarkedPRM α μ F} {X Y : Ω → Path D} {τ : Ω → WithTop ℝ≥0}
    {s t T : ℝ≥0} {ε M : ℝ}

variable {x y : Path D} {U : ℝ≥0} {ν : Measure Point} {C : State D}

lemma clock_pull (f : ℝ≥0 → ℝ) (u : ℝ≥0) :
    ((∫ v in Ioc 0 u, f v ∂clock) = ∫ r in (0:ℝ)..(u:ℝ), f r.toNNReal) ∧
    (IntegrableOn f (Ioc 0 u) clock →
      IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume 0 u) := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hs : Ioc (0:ℝ) u ⊆ range NNReal.toReal := by
    rw [NNReal.range_coe]
    exact fun _ h => h.1.le
  have hp : NNReal.toReal ⁻¹' Ioc (0:ℝ) u = Ioc 0 u := rfl
  constructor
  · have h := he.setIntegral_map (μ := clock) (fun r : ℝ => f r.toNNReal) (Ioc 0 u)
    rw [clock,he.map_comap,Measure.restrict_restrict_of_subset hs,hp] at h
    rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ ↑u from u.val_nonneg)]
    simpa using h.symm
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0:ℝ) ≤ ↑u from u.val_nonneg),
      he.integrableOn_iff_comap hs,hp]
    simp [Function.comp_def,clock]

def curve (P : Model D) (α : Index) (ε M : ℝ) (x : Path D) (C : State D)
    (v : ℝ) (i : ↥D) :=
  C i + ∫ r in (0:ℝ)..v, speed P α ε M x i r.toNNReal

lemma curve_cont (hi : ∀ i, IntegrableOn (speed P α ε M x i) (Ioc 0 U) clock)
    (C : State D) :
    ContinuousOn (curve P α ε M x C) (Icc (0:ℝ) U) := by
  apply continuousOn_pi.mpr
  intro i
  have h := intervalIntegral.continuousOn_primitive_interval' ((clock_pull _ U).2 (hi i)) left_mem_uIcc
  rw [uIcc_of_le (show (0:ℝ) ≤ ↑U from U.val_nonneg)] at h
  exact continuousOn_const.add h

lemma curve_pre {f : ℝ → State D} (hf : ContinuousOn f (Icc (0:ℝ) U))
    (he : ∀ v ∈ Ico s t, x v = f v) (ht : t ≤ U) {u : ℝ≥0} (hu : u ∈ Ioc s t) :
    pre x u = f u := by
  have : NeBot (𝓝[<] u) := nhdsLT_neBot_of_exists_lt ⟨s,hu.1⟩
  have hh : Tendsto NNReal.toReal (𝓝[<] u) (𝓝[Icc (0:ℝ) U] (u:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨NNReal.continuous_coe.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact ⟨v.val_nonneg,(show v < u from hv).le.trans (hu.2.trans ht)⟩
  apply leftLim_eq_of_tendsto
  apply ((hf u ⟨(show (0:ℝ) ≤ ↑u from u.val_nonneg),hu.2.trans ht⟩).tendsto.comp hh).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu.1)] with v hv hs
  exact (he v ⟨(show s < v from hs).le,(show v < u from hv).trans_le hu.2⟩).symm

lemma drift_cont (P : Model D) (c : ℝ) (i : ↥D) :
    Continuous (fun a => drift P c a i) := by
  obtain ⟨K,hK⟩ := P.lip
  have hb := hK.continuous
  have h (k : ℤ) : Continuous (fun a : State D => ext0 a k) := by
    unfold ext0
    split
    · exact continuous_apply _
    · exact continuous_const
  unfold drift heat
  exact ((((h _).add (h _)).sub (continuous_const.mul (continuous_apply i))).div_const _).sub
    (continuous_const.mul (hb.comp (continuous_apply i)))

theorem curve_segment (hi : ∀ i, IntegrableOn (speed P α ε M x i) (Ioc 0 U) clock)
    (hε : 0 < ε) (hM : ε < M) (hst : s ≤ t) (ht : t ≤ U)
    (he : ∀ v ∈ Ico s t, x v = curve P α ε M x C v) :
    Segment P (compensation α ε) s t (curve P α ε M x C) := by
  let f := curve P α ε M x C
  have hf := curve_cont hi C
  intro u hu i
  let clip := fun r : ℝ => max 0 (min (U:ℝ) r)
  have hc : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hm : MapsTo clip univ (Icc (0:ℝ) U) := fun r _ =>
    ⟨le_max_left _ _,max_le (show (0:ℝ) ≤ ↑U from U.val_nonneg) (min_le_left _ _)⟩
  let g := fun r => drift P (compensation α ε) (f (clip r)) i
  have hg : Continuous g := (drift_cont P _ i).comp
    (continuousOn_univ.mp (hf.comp hc.continuousOn hm))
  have eg (r : ℝ) (hr : r ∈ Icc (s:ℝ) t) :
      g r = drift P (compensation α ε) (f r) i := by
    have hlo := (show (0:ℝ) ≤ ↑s from s.val_nonneg).trans hr.1
    have hhi := hr.2.trans (show (t:ℝ) ≤ U from ht)
    simp [g,clip,min_eq_right hhi,max_eq_right hlo]
  have hd := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (s:ℝ) u)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add (f s i)
  rw [eg u hu] at hd
  apply hd.hasDerivWithinAt.congr_of_mem _ hu
  intro v hv
  have hj (r : ℝ) (hr : r ∈ Icc (s:ℝ) t) :
      IntervalIntegrable (fun z : ℝ => speed P α ε M x i z.toNNReal) volume 0 r := by
    apply ((clock_pull _ U).2 (hi i)).mono_set
    rw [uIcc_of_le (show (0:ℝ) ≤ ↑U from U.val_nonneg),uIcc_of_le ((show (0:ℝ) ≤ ↑s from s.val_nonneg).trans hr.1)]
    exact Icc_subset_Icc le_rfl (hr.2.trans (show (t:ℝ) ≤ U from ht))
  change C i + (∫ r in (0:ℝ)..v, speed P α ε M x i r.toNNReal) =
    (C i + ∫ r in (0:ℝ)..(s:ℝ), speed P α ε M x i r.toNNReal) + ∫ r in (s:ℝ)..v, g r
  rw [add_assoc, add_right_inj,← sub_eq_iff_eq_add',
    intervalIntegral.integral_interval_sub_left (hj v hv) (hj s ⟨le_rfl,hst⟩)]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le hv.1]
  intro r hr
  have hr0 := (show (0:ℝ) ≤ ↑s from s.val_nonneg).trans hr.1.le
  have hrt := hr.2.trans_le hv.2
  have hq : r.toNNReal ∈ Ioo s t := by
    change (s:ℝ) < (r.toNNReal : ℝ) ∧ (r.toNNReal : ℝ) < t
    rw [Real.coe_toNNReal _ hr0]
    exact ⟨hr.1,hrt⟩
  rw [eg r ⟨hr.1.le,hrt.le⟩]
  dsimp only [speed,amp]
  rw [he _ ⟨hq.1.le,hq.2⟩,curve_pre hf he ht ⟨hq.1,hq.2.le⟩,Real.coe_toNNReal _ hr0,
    compensation_split α hε hM]
  unfold drift f
  ring

end Unified.Theory11
