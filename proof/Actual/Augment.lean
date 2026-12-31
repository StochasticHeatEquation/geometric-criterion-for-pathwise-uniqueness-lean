import Actual.Subsequence
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory

/-- Add every ambient null set to a sub-σ-field, retaining all events agreeing
almost surely with its events. The ambient measure need not be complete here. -/
@[instance_reducible] def aug {Ω : Type*} {m : MeasurableSpace Ω} (P : @Measure Ω m) (G : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' s := ∃ t, MeasurableSet[G] t ∧ s =ᵐ[P] t
  measurableSet_empty := ⟨∅,MeasurableSet.empty,by exact ae_of_all _ fun _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro s ⟨t,ht,he⟩
    exact ⟨tᶜ,ht.compl,he.compl⟩
  measurableSet_iUnion := by
    intro f h
    choose t ht he using h
    refine ⟨_,MeasurableSet.iUnion ht,?_⟩
    filter_upwards [ae_all_iff.mpr he] with x hx
    simp only [mem_iUnion]
    exact exists_congr fun i => hx i

theorem aug_le {G : MeasurableSpace Ω} (hg : G ≤ m) [P.IsComplete] : aug P G ≤ m := by
  rintro s ⟨t,ht,he⟩
  let : MeasurableSpace Ω := m
  exact (show NullMeasurableSet s P from ⟨t,hg t ht,he⟩).measurable_of_complete

theorem le_aug (P : Measure Ω) (G : MeasurableSpace Ω) : G ≤ aug P G :=
  fun s hs => ⟨s,hs,ae_of_all _ fun _ => Iff.rfl⟩

theorem aug_mono {G H : MeasurableSpace Ω} (h : G ≤ H) : aug P G ≤ aug P H := by
  rintro s ⟨t,ht,he⟩
  exact ⟨t,h _ ht,he⟩

theorem aug_meas {E : Type*} [MeasurableSpace E] {f g : Ω → E} {G : MeasurableSpace Ω}
    (hg : Measurable[G] g) (he : f =ᵐ[P] g) : Measurable[aug P G] f := by
  intro s hs
  exact ⟨_,hg hs,he.preimage _⟩

theorem aug_indep {G H : MeasurableSpace Ω} (h : Indep G H P) :
    Indep (aug P G) (aug P H) P := by
  rw [Indep_iff] at *
  rintro s t ⟨s',hs,he⟩ ⟨t',ht,he'⟩
  rw [measure_congr he,measure_congr he',measure_congr (he.inter he'),h _ _ hs ht]

variable [IsProbabilityMeasure P] (D : MarkedPRM δ P F) {t : ℝ≥0}

theorem future_measure (A : Window δ) (ht : ∀ p ∈ A.carrier, t < p.1) :
    Measurable[aug P (futureCounts D.count t)] (fun ω => (D.N ω).restrict A.carrier) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let B : Window δ := ⟨s ∩ A.carrier,hs.inter A.measurable,
    ne_top_of_le_ne_top A.finite (measure_mono inter_subset_right)⟩
  have hb : Measurable[futureCounts D.count t] (D.count B) :=
    Measurable.of_comap_le (le_iSup (fun U : {U : Window δ // ∀ z ∈ U.carrier, t < z.1} =>
      MeasurableSpace.comap (D.count U.val) inferInstance) ⟨B,fun z hz => ht z hz.2⟩)
  refine aug_meas ((measurable_of_countable fun n : ℕ => (n:ℝ≥0∞)).comp hb) ?_
  filter_upwards [D.version B] with ω hw
  exact (Measure.restrict_apply hs).trans hw

theorem future_integral (A : Window δ) (ht : ∀ p ∈ A.carrier, t < p.1)
    {g : Point → ℝ} (hm : Measurable g) (hg : ∀ p, 0 ≤ g p) (hs : ∀ p ∉ A.carrier, g p = 0) :
    Measurable[aug P (futureCounts D.count t)] (fun ω => ∫ p, g p ∂D.N ω) := by
  have he (ω : Ω) : (∫ p, g p ∂D.N ω) =
      (∫⁻ p, ENNReal.ofReal (g p) ∂(D.N ω).restrict A.carrier).toReal := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg) hm.aestronglyMeasurable
  simp_rw [he]
  exact ((Measure.measurable_lintegral hm.ennreal_ofReal).comp (future_measure D A ht)).ennreal_toReal

theorem future_cell (L : Layer δ k) (i : ℕ) {c : Node} (hf : 2 ≤ c.1)
    (ht : t ≤ start i c) :
    Measurable[aug P (futureCounts D.count t)] (fun ω => Limit.raw D L ω (address i c)) := by
  let U := stop i c
  let g : Point → ℝ := fun p => ((tile i c).indicator (fun _ => (1:ℝ)) ((p.1:ℝ),p.2.1)) * weight L p.2.2
  let A := window L U (cell i c).carrier (cell i c).measurable (cell i c).finiteVolume
  let B : Window δ := ⟨A.carrier ∩ {p | t < p.1},
    A.measurable.inter (measurableSet_lt measurable_const measurable_fst),
    ne_top_of_le_ne_top A.finite (measure_mono inter_subset_left)⟩
  have hm : Measurable g := ((measurable_const.indicator (tile_meas i c)).comp
    ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd.fst)).mul
      ((Limit.weight_meas L).comp measurable_snd.snd)
  have hg (p : Point) : 0 ≤ g p := by
    refine mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) ?_
    exact indicator_nonneg (fun z hz => (L.limits z hz).1) _
  have hs (p : Point) (h : p ∉ B.carrier) : g p = 0 := by
    by_cases hp : ((p.1:ℝ),p.2.1) ∈ tile i c
    · obtain ⟨h1,h2⟩ := (tile_eq hf _ _).mp hp
      have hn : p.2.2 ∉ L.S := fun hu => h ⟨⟨⟨bot_le.trans_lt h1.1,h1.2⟩,h2,hu⟩,ht.trans_lt h1.1⟩
      simp [g,weight,hn]
    simp [g,hp]
  have he (ω : Ω) : Limit.raw D L ω (address i c) =
      (∫ p, g p ∂D.N ω) - (∫ p in {p : Point | p.1 ≤ U}, g p ∂intensity δ) := by
    rw [Limit.raw,coordinate_at _ _ hf]
    refine (congrFun (cell_value D L hf (le_refl U)).symm ω).trans ?_
    change (∫ p in {p : Point | p.1 ≤ U}, g p ∂D.N ω) - _ = _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => hs p fun h => hp h.1.1.2)]
    rfl
  simp_rw [he]
  exact (future_integral D B (fun _ hp => hp.2) hm hg hs).sub measurable_const

end SHEClosed.Actual.Tight
