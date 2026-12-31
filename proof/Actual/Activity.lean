import Actual.History
open MeasureTheory SheTheorem Filter Set Unified Unified.Absorption
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Driven
variable {p : Scheme} {h u v : Profile} {t r : ℝ}
open Stable ProbabilityTheory
variable {M M' : Tape} {μ : FiniteMeasure ℝ} {d : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] {α : Index} {k : ℕ} (D : MarkedPRM α P F) (L : Limit.Layer α k)


theorem finitely_many (ν : Measure Point) {s : Set Point} (h : ν s ≠ ∞) :
    {z ∈ s | 1 ≤ ν {z}}.Finite := by
  classical
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt h
  by_contra hi
  obtain ⟨u,hu,hf,hc⟩ := Set.Infinite.exists_subset_ncard_eq hi n
  rw [ncard_eq_toFinset_card u hf] at hc
  have he : (n:ℝ≥0∞) ≤ ν s := by
    calc
      _ = ∑ _z ∈ hf.toFinset, (1:ℝ≥0∞) := by simp [hc]
      _ ≤ ∑ z ∈ hf.toFinset, ν {z} :=
        Finset.sum_le_sum fun z hz => (hu (hf.mem_toFinset.mp hz)).2
      _ = ν (⋃ z ∈ hf.toFinset, ({z} : Set Point)) := by
        symm
        apply measure_biUnion_finset _ (fun z _ => measurableSet_singleton z)
        intro i _ j _ hij
        exact disjoint_singleton.mpr hij
      _ ≤ ν s := by
        apply measure_mono
        intro z hz
        obtain ⟨y,hy,hz⟩ := mem_iUnion₂.mp hz
        exact (mem_singleton_iff.mp hz).symm ▸ (hu (hf.mem_toFinset.mp hy)).1
  exact hn.not_ge he

theorem sparse_history : ∀ᵐ ω ∂P, ∀ t, Sparse (history k (observed D L ω) t) := by
  classical
  filter_upwards [(Limit.boxes D L).1,D.unit_atoms] with ω hb ha
  intro t
  let ν := observed D L ω
  let s := sector k t
  have hf : ν s ≠ ∞ := ne_top_of_le_ne_top (hb.2.1 t)
    (measure_mono (show s ⊆ region k t from fun z hz => ⟨⟨hz.1,hz.2.1.le⟩,hz.2.2⟩))
  have hs := finitely_many ν hf
  refine ⟨hs.toFinset,?_⟩
  change ∀ᵐ z ∂(clean k ν).restrict s, z ∈ hs.toFinset
  rw [clean_eq (show Boxes k ν from hb),ae_restrict_iff' (sector_meas _ _)]
  have hm : MeasurableSet {z | z ∈ s → z ∈ hs.toFinset} := by
    simp only [imp_iff_not_or]
    exact (sector_meas k t).compl.union hs.toFinset.measurableSet
  apply (ae_map_iff (Limit.relabel_meas L).aemeasurable hm).mpr
  filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem (Limit.markSet_meas L)] with z hz hZ hmem
  apply hs.mem_toFinset.mpr
  refine ⟨hmem,hz.trans ?_⟩
  change D.N ω {z} ≤ ((D.N ω).restrict (Limit.markSet L)).map (Limit.relabel L) {Limit.relabel L z}
  rw [Measure.map_apply (Limit.relabel_meas L) (measurableSet_singleton _),
    Measure.restrict_apply (Limit.relabel_meas L (measurableSet_singleton _))]
  exact measure_mono (singleton_subset_iff.mpr ⟨rfl,hZ⟩)

theorem history_past {ν : Measure Point} (hν : Boxes k ν) {T s : ℝ≥0} (h : s ≤ T) :
    (history k ν s : Measure Point).restrict (earlier s) =
    (history k ν T : Measure Point).restrict (earlier s) := by
  change ((clean k ν).restrict (sector k s)).restrict (earlier s) = ((clean k ν).restrict (sector k T)).restrict (earlier s)
  rw [clean_eq hν,Measure.restrict_restrict (earlier_meas _),Measure.restrict_restrict (earlier_meas _)]
  congr 1
  ext z
  simp only [earlier,sector,mem_inter_iff,mem_ofPred_eq,NNReal.coe_lt_coe]
  exact ⟨fun hz => ⟨hz.1,hz.2.1,hz.1.2.trans_le h,hz.2.2.2⟩,
    fun hz => ⟨hz.1,hz.2.1,hz.1.2,hz.2.2.2⟩⟩

theorem generated_at (p : Scheme) (μ : FiniteMeasure ℝ) (hd : 0 < d)
    {ω : Ω} (hν : Boxes k (observed D L ω)) {s T : ℝ≥0}
    (hs : Sparse (history k (observed D L ω) T)) (ht : 0 < s) (h : s ≤ T) (y : ℝ) :
    (generated D L p μ d s ω y : ℝ) =
      field p μ d (history k (observed D L ω) T) s y := by
  rw [generated,field_past p μ d (history_past hν h) (NNReal.coe_pos.mpr ht),
    Real.coe_toNNReal _ (finite_solution p μ hd hs (NNReal.coe_pos.mpr ht) y).1]

end SHEClosed.Actual.Driven
