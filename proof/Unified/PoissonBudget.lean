import Unified.PoissonPredictable
import Mathlib.MeasureTheory.Integral.Indicator

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {E : Set (Ω × Point)}


/-- Accumulated intensity of a deterministic section. -/
def clockMass (a : Index) (V : Set Point) (t : ℝ≥0) :=
  intensity a ({p : Point | p.1 ≤ t} ∩ V)

theorem clockMass_mono (a : Index) (V : Set Point) : Monotone (clockMass a V) :=
  fun _ _ h => measure_mono (fun _ hp => ⟨hp.1.trans h, hp.2⟩)

theorem no_fixed_time (a : Index) (t : ℝ≥0) :
    ∀ᵐ p ∂intensity a, p.1 ≠ t := by
  have ht : ∀ᵐ s ∂(volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ), s ≠ t := by
    rw [ae_iff, show {s : ℝ≥0 | ¬ s ≠ t} = {t} by ext; simp]
    apply nonpos_iff_eq_zero.mp
    apply (Measure.comap_apply_le _ _ (measurableSet_singleton _).nullMeasurableSet).trans
    simp
  exact Measure.quasiMeasurePreserving_fst.ae ht

theorem clockMass_zero (a : Index) (V : Set Point) : clockMass a V 0 = 0 := by
  apply nonpos_iff_eq_zero.mp
  have h := no_fixed_time a 0
  rw [ae_iff] at h
  rw [← h]
  apply measure_mono
  intro p hp
  exact fun hne => hne (le_antisymm hp.1 bot_le)

theorem clockMass_continuous {V : Set Point} (hv : intensity a V ≠ ∞) :
    Continuous (clockMass a V) := by
  let ν := (intensity a).restrict V
  have hν : IsFiniteMeasure ν := ⟨by simpa [ν] using lt_top_iff_ne_top.mpr hv⟩
  have h (t : ℝ≥0) : MeasurableSet {p : Point | p.1 ≤ t} :=
    measurableSet_le measurable_fst measurable_const
  have eq : clockMass a V = fun t => ν {p : Point | p.1 ≤ t} :=
    funext fun t => (Measure.restrict_apply (h t)).symm
  rw [eq, continuous_iff_continuousAt]
  intro t
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 t) (h t) h ?_
  filter_upwards [ae_restrict_of_ae (no_fixed_time a t)] with p hp
  rcases lt_or_gt_of_ne hp with hlt|hgt
  · filter_upwards [lt_mem_nhds hlt] with r hr
    exact iff_of_true (le_of_lt hr) hlt.le
  · filter_upwards [gt_mem_nhds hgt] with r hr
    exact iff_of_false (not_le_of_gt hr) hgt.not_ge

theorem clockMass_tendsto (a : Index) (V : Set Point) :
    Tendsto (clockMass a V) atTop (𝓝 (intensity a V)) := by
  let S := fun t : ℝ≥0 => {p : Point | p.1 ≤ t} ∩ V
  have hm : Monotone S := fun _ _ h _ hp => ⟨hp.1.trans h, hp.2⟩
  have he : (⋃ t, S t) = V := by
    ext p
    exact ⟨fun h => (mem_iUnion.mp h).choose_spec.2, fun h => mem_iUnion.mpr ⟨p.1, le_refl p.1, h⟩⟩
  have h := tendsto_measure_iUnion_atTop (μ := intensity a) hm
  rw [he] at h
  exact h

theorem clockMass_hits {V : Set Point} (hv : intensity a V ≠ ∞)
    {r : ℝ≥0∞} (hr : r < intensity a V) : ∃ t, clockMass a V t = r := by
  obtain ⟨t,ht⟩ := ((clockMass_tendsto a V).eventually (lt_mem_nhds hr)).exists
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc (show (0:ℝ≥0) ≤ t from bot_le)
    (clockMass_continuous hv).continuousOn (show r ∈ _ from
      ⟨by rw [clockMass_zero]; exact bot_le, ht.le⟩)
  exact ⟨u,hu⟩

theorem clockMass_clip {V : Set Point} (hv : intensity a V ≠ ∞) (K : ℝ≥0∞) :
    intensity a (V ∩ {p : Point | clockMass a V p.1 ≤ K}) =
      min K (intensity a V) := by
  let U := V ∩ {p : Point | clockMass a V p.1 ≤ K}
  have mono := clockMass_mono a V
  have hUV : intensity a U ≤ intensity a V := measure_mono inter_subset_left
  apply le_antisymm
  · refine le_min (le_of_not_gt fun h => ?_) hUV
    obtain ⟨r,hr,h'⟩ := exists_between h
    obtain ⟨t,ht⟩ := clockMass_hits hv (h'.trans_le hUV)
    have hu : intensity a U ≤ clockMass a V t := by
      apply measure_mono
      rintro p ⟨hp,hp'⟩
      have hlt : p.1 < t := lt_of_not_ge fun h =>
        hr.not_ge ((ht.symm.le.trans (mono h)).trans hp')
      exact ⟨hlt.le,hp⟩
    exact h'.not_ge (hu.trans_eq ht)
  · apply le_of_not_gt
    intro h
    obtain ⟨r,hr,h'⟩ := exists_between h
    obtain ⟨t,ht⟩ := clockMass_hits hv (h'.trans_le (min_le_right _ _))
    have hu : clockMass a V t ≤ intensity a U := by
      apply measure_mono
      exact fun p hp => ⟨hp.2, (mono hp.1).trans (ht.le.trans
        (h'.le.trans (min_le_left _ _)))⟩
    exact hr.not_ge (ht.symm.le.trans hu)

theorem clockMass_adapted (h : MarkedPredictable F (E.indicator (fun _ => (1:ℝ))))
    (a : Index) (t : ℝ≥0) :
    Measurable[F t] (fun ω => clockMass a (Prod.mk ω ⁻¹' E) t) := by
  let : MeasurableSpace Ω := F t
  let c (p : Ω × Point) : Iic t := ⟨min p.2.1 t, min_le_right p.2.1 t⟩
  have hc : Measurable c := (measurable_snd.fst.min measurable_const).subtype_mk
  have hm : Measurable (fun p : Ω × Point =>
      E.indicator (fun _ => (1:ℝ)) (p.1,min p.2.1 t,p.2.2)) := by
    have hu := (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      (hc.prodMk measurable_fst)
    exact Measurable.comp h (hu.prodMk measurable_snd.snd)
  have hs : MeasurableSet {p : Ω × Point | p.2.1 ≤ t ∧ p ∈ E} := by
    convert (measurableSet_le measurable_snd.fst (measurable_const (a := t))).inter
      (measurableSet_eq_fun hm (measurable_const (a := (1:ℝ)))) using 1
    ext ⟨ω,q,x⟩
    simp only [mem_ofPred_eq, mem_inter_iff]
    apply and_congr_right
    intro hq
    rw [min_eq_left hq]
    by_cases he : (ω,q,x) ∈ E <;> simp [he]
  exact measurable_measure_prodMk_left (ν := intensity a) hs

/-- The predictable cutoff is expressed through a countable set of strictly earlier
observation times, retaining even the crossing time. -/
theorem clockMass_predictable (h : MarkedPredictable F (E.indicator (fun _ => (1:ℝ))))
    (hv : ∀ ω, intensity a (Prod.mk ω ⁻¹' E) ≠ ∞) (K : ℝ≥0∞) :
    MeasurableSet[F.predictable]
      {p : ℝ≥0 × Ω | clockMass a (Prod.mk p.2 ⁻¹' E) p.1 ≤ K} := by
  let q := denseSeq ℝ≥0
  let C := fun ω => clockMass a (Prod.mk ω ⁻¹' E)
  let B := fun n => Ioi (q n) ×ˢ {ω | K < C ω (q n)}
  have hb (n) : MeasurableSet[F.predictable] (B n) :=
    measurableSet_predictable_Ioi_prod
      (measurableSet_lt measurable_const (clockMass_adapted h a (q n)))
  have eq : {p : ℝ≥0 × Ω | clockMass a (Prod.mk p.2 ⁻¹' E) p.1 ≤ K} = (⋃ n, B n)ᶜ := by
    ext ⟨t,ω⟩
    change C ω t ≤ K ↔ _
    rw [mem_compl_iff, mem_iUnion]
    constructor
    · rintro ht ⟨n, hn, hgt⟩
      exact hgt.not_ge ((clockMass_mono a _ (le_of_lt hn)).trans ht)
    · intro hn
      apply le_of_not_gt
      intro ht
      have ht0 : 0 < t := by
        apply lt_of_le_of_ne bot_le
        intro he
        rw [← he] at ht
        exact (clockMass_zero a _).le.not_gt (lt_of_le_of_lt bot_le ht)
      have hm : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht0⟩
      have hc : Continuous (C ω) := clockMass_continuous (hv ω)
      have he : ∀ᶠ r in 𝓝[<] t, K < C ω r :=
        (hc.continuousWithinAt (s := Iio t)).eventually (lt_mem_nhds ht)
      obtain ⟨r,hr,hr'⟩ := (he.and self_mem_nhdsWithin).exists
      obtain ⟨_,⟨n,rfl⟩,hl,hu⟩ := (denseRange_denseSeq ℝ≥0).exists_between
        (show r < t from hr')
      exact hn ⟨n,hu,hr.trans_le (clockMass_mono a _ hl.le)⟩
  rw [eq]
  exact (MeasurableSet.iUnion hb).compl

/-- Predictably thin an event in a finite deterministic window to an exact
samplewise intensity budget. The construction works also for K = 0 and K = ∞. -/
theorem truncate_budget (h : MarkedPredictable F (E.indicator (fun _ => (1:ℝ))))
    (S : Window a) (hS : E ⊆ univ ×ˢ S.carrier) (K : ℝ≥0∞) :
    ∃ U : Set (Ω × Point), U ⊆ E ∧ MarkedPredictable F (U.indicator (fun _ => (1:ℝ))) ∧
      ∀ ω, intensity a (Prod.mk ω ⁻¹' U) = min K (intensity a (Prod.mk ω ⁻¹' E)) := by
  have hv (ω : Ω) : intensity a (Prod.mk ω ⁻¹' E) ≠ ∞ :=
    ne_top_of_le_ne_top S.finite (measure_mono (fun p hp => (hS (show (ω,p) ∈ E from hp)).2))
  let B := {p : Ω × Point | clockMass a (Prod.mk p.1 ⁻¹' E) p.2.1 ≤ K}
  refine ⟨B ∩ E, inter_subset_right, ?_, fun ω => ?_⟩
  · rw [← indicator_indicator]
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.indicator h
      (measurable_fst (β := ℝ × ℝ) (clockMass_predictable h hv K))
  · rw [inter_comm]
    exact clockMass_clip (hv ω) K

end Unified.Stable
#print axioms Unified.Stable.truncate_budget
