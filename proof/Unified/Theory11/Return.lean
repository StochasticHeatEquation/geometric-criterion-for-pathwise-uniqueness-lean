import Unified.Theory11.Growth

noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {ε M : ℝ} {s t T : ℝ≥0}
    {ms : List (Mark D)} {S : Finset Point} {ν : Measure Point}

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X : Ω → Path D}
    {x : Path D} {a : Ω → State D} {A : State D × ℝ → State D}

variable {u : ℝ≥0} {i : ↥D} {f : ℝ → State D}

lemma drift_int (P : Model D) (c : ℝ) (T : ℝ≥0) (i : ↥D) (hx : IsCadlag x) :
    IntegrableOn (fun v => drift P c (x v) i) (Ioc 0 T) clock := by
  have hd := hx.continuous_comp (drift_cont P c i)
  obtain ⟨B,hB⟩ := (isBounded_image_of_isCadlag_of_isCompact
    (hd.continuous_comp continuous_norm) (isCompact_Icc (a := (0:ℝ≥0)) (b := T))).bddAbove
  refine (integrableOn_const (μ := clock) (s := Ioc 0 T) (C := B)
    (by rw [clock_Ioc (show (0:ℝ≥0) ≤ T from bot_le)]; finiteness)).mono'
      hd.isRightContinuous.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  exact hB ⟨v,⟨hv.1.le,hv.2⟩,rfl⟩

lemma segment_pre (hf : ContinuousOn f (Icc (s:ℝ) t))
    (he : ∀ v ∈ Ico (s:ℝ) t, x v.toNNReal = f v) (hu : u ∈ Ioc s t) :
    pre x u = f u := by
  have : NeBot (𝓝[<] u) := nhdsLT_neBot_of_exists_lt ⟨s,hu.1⟩
  have hh : Tendsto NNReal.toReal (𝓝[<] u) (𝓝[Icc (s:ℝ) t] (u:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨NNReal.continuous_coe.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu.1)] with v hv hs
    exact ⟨(show s < v from hs).le,(show v < u from hv).le.trans hu.2⟩
  apply leftLim_eq_of_tendsto
  apply ((hf u ⟨hu.1.le,hu.2⟩).tendsto.comp hh).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu.1)] with v hv hs
  simpa using (he v ⟨(show s < v from hs).le,(show v < u from hv).trans_le hu.2⟩).symm

def prim (P : Model D) (α : Index) (ε M : ℝ) (x : Path D) (i : ↥D) (v : ℝ≥0) :=
  ∫ w in Ioc 0 v, speed P α ε M x i w ∂clock

lemma arc_increment (hε : 0 < ε) (hM : ε < M)
    (hi : IntegrableOn (speed P α ε M x i) (Ioc 0 T) clock)
    (hf : Segment P (compensation α ε) s t f)
    (he : ∀ v ∈ Ico (s:ℝ) t, x v.toNNReal = f v)
    (ht : t ≤ T) (hu : u ∈ Icc s t) :
    prim P α ε M x i u - prim P α ε M x i s = f u i - f s i := by
  have hsu : (s:ℝ) ≤ (u:ℝ) := hu.1
  have hint (r : ℝ≥0) (hr : r ≤ T) := (clock_pull _ r).2
    (hi.mono_set (Ioc_subset_Ioc le_rfl hr))
  have hr := hint u (hu.2.trans ht)
  have hs := hint s (hu.1.trans (hu.2.trans ht))
  rw [prim,prim,(clock_pull _ u).1,(clock_pull _ s).1,
    intervalIntegral.integral_interval_sub_left hr hs]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun v => f v i) hsu ?_ ?_ (hs.symm.trans hr)
  · exact (continuous_apply i).comp_continuousOn ((segment_continuous hf).mono
      (Icc_subset_Icc le_rfl (show (u:ℝ) ≤ t from hu.2)))
  intro v hv
  have hv' : v ∈ Ioo (s:ℝ) t := ⟨hv.1,hv.2.trans_le hu.2⟩
  have hv0 := s.val_nonneg.trans hv.1.le
  have hq : v.toNNReal ∈ Ioc s t := by
    change (s:ℝ) < (v.toNNReal:ℝ) ∧ (v.toNNReal:ℝ) ≤ t
    rw [Real.coe_toNNReal _ hv0]
    exact ⟨hv.1,hv'.2.le⟩
  have hd := (hf v ⟨hv.1.le,hv'.2.le⟩ i).hasDerivAt (Icc_mem_nhds hv.1 hv'.2)
  have eq : speed P α ε M x i v.toNNReal = drift P (compensation α ε) (f v) i := by
    unfold speed amp
    rw [he v ⟨hv.1.le,hv'.2⟩,segment_pre (segment_continuous hf) he hq,
      Real.coe_toNNReal _ hv0,compensation_split α hε hM]
    unfold drift
    ring
  rw [eq]
  exact hd

theorem follows_sum (hε : 0 < ε) (hM : ε < M)
    (hi : IntegrableOn (speed P α ε M x i) (Ioc 0 T) clock)
    (hr : Recorded P ε M T s S ms) {b : State D}
    (hf : Follows P (compensation α ε) T (fun v => x v.toNNReal) ms s b) (hu : u ∈ Icc s T) :
    x u i = b i + (prim P α ε M x i u - prim P α ε M x i s) +
      ∑ q ∈ S, kernel P ε M i x u q := by
  induction hr generalizing b with
  | @nil s hs =>
    rw [Follows] at hf
    have he := arc_increment hε hM hi hf.2.2 (fun _ _ => rfl) le_rfl hu
    rw [Finset.sum_empty, add_zero,he,hf.2.1]
    simp
  | @cons s S q j ms hq hb hz hs ht tail ih =>
    rw [Follows] at hf
    obtain ⟨_,g,hg,hd,hpre,htail⟩ := hf
    by_cases huq : u < q.1
    · have he := arc_increment hε hM hi hd hpre hb.1.2 (u := u) ⟨hu.1,huq.le⟩
      have hv : x u = g u := by simpa using hpre u ⟨hu.1,huq⟩
      rw [Finset.sum_eq_zero,add_zero,he,hg,hv]
      · ring
      intro p hp
      have hl : u < p.1 := by
        by_cases h : p = q
        · exact h.symm ▸ huq
        exact huq.trans (ht _ (Finset.mem_erase.mpr ⟨h,hp⟩))
      simp [kernel,noise,hl.not_ge]
    have hqu := le_of_not_gt huq
    have hc := ih htail ⟨hqu,hu.2⟩
    have he := arc_increment hε hM hi hd hpre hb.1.2 (u := q.1) ⟨hs.le,le_rfl⟩
    have hp := segment_pre (segment_continuous hd) hpre (u := q.1) ⟨hs,le_rfl⟩
    have hj := kernel_jump hb hε _ hp i
    have hk : kernel P ε M i x u q = kernel P ε M i x q.1 q := by simp [kernel,noise,hqu]
    rw [hg] at he
    rw [hc,← Finset.add_sum_erase _ _ hq,hk,show (actualMark j q hz).time = (q.1:ℝ) from rfl,← hj]
    linarith


theorem driven_balance (h : Driven P N ε M T a X) (hε : 0 < ε) (hM : ε < M) (i : ↥D) :
    ∀ᵐ ω ∂μ, Balance P α ε M (X ω) (N.N ω) T i := by
  filter_upwards [h.follows] with ω hw
  obtain ⟨S,l,hs,hr,hf⟩ := hw
  have hi : IntegrableOn (speed P α ε M (X ω) i) (Ioc 0 T) clock :=
    (drift_int P (compensation α M) T i (h.paths ω)).sub
      ((amp_int hε hM i (driven_pred h 0 T i) (h.paths ω)).const_mul _)
  refine ⟨hi,?_⟩
  intro u hu
  have he := follows_sum hε hM hi hr hf (u := u) ⟨bot_le,hu⟩
  rw [kernel_sum hs _ _ hu,h.starts]
  simpa [prim] using he

lemma integral_diff {V : ℝ≥0 → ℝ} (hi : IntegrableOn V (Ioc 0 T) clock)
    (hs : s ≤ u) (hu : u ≤ T) :
    (∫ v in Ioc 0 u, V v ∂clock) - (∫ v in Ioc 0 s, V v ∂clock) =
      ∫ v in Ioc s u, V v ∂clock := by
  have he := setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl s)) measurableSet_Ioc
    (hi.mono_set (Ioc_subset_Ioc le_rfl (hs.trans hu)))
    (hi.mono_set (Ioc_subset_Ioc (show 0 ≤ s from bot_le) hu))
  rw [Ioc_union_Ioc_eq_Ioc (show 0 ≤ s from bot_le) hs] at he
  exact sub_eq_iff_eq_add'.mpr he


end Unified.Theory11
