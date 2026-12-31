import Unified.DotTakeover.G04Laplace.G04GridMeshR4
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 700000
namespace G04.Dual.Grid

/-- Exact measurable finite partition by the true equispaced mesh,
retaining the same selector on the right-closed physical cells. Works
for arbitrary nonnegative tests without an additional measurability
assumption on the integrands. -/
theorem mesh_partition_lintegral {E : Type*} [MeasurableSpace E] (M : Measure E)
    (read : E → ℝ) (hr : Measurable read) {T : ℝ≥0} (hT : 0 < T)
    (n : ℕ) (g : ℕ → E → ℝ≥0∞) :
    (∑ i ∈ Finset.range (n+1), ∫⁻ z in read ⁻¹' Ioc (mesh T n i:ℝ) (mesh T n (i+1):ℝ), g i z ∂M) =
      ∫⁻ z in read ⁻¹' Ioc (0:ℝ) (T:ℝ), g (meshIndex T n (read z).toNNReal) z ∂M := by
  have hm (k : ℕ) (hk : k ≤ n+1) :
      (∑ i ∈ Finset.range k, ∫⁻ z in read ⁻¹' Ioc (mesh T n i:ℝ) (mesh T n (i+1):ℝ), g i z ∂M) =
      ∫⁻ z in read ⁻¹' Ioc (0:ℝ) (mesh T n k:ℝ), g (meshIndex T n (read z).toNNReal) z ∂M := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hkt : mesh T n (k+1) ≤ T := (mesh_mono T n hk).trans_eq (mesh_end T n)
      have hsplit : read ⁻¹' Ioc (0:ℝ) (mesh T n (k+1):ℝ) =
          read ⁻¹' Ioc (0:ℝ) (mesh T n k:ℝ) ∪ read ⁻¹' Ioc (mesh T n k:ℝ) (mesh T n (k+1):ℝ) := by
        rw [← preimage_union,Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg _)
          (NNReal.coe_le_coe.mpr (mesh_mono T n (Nat.le_succ k)))]
      have hdis : Disjoint (read ⁻¹' Ioc (0:ℝ) (mesh T n k:ℝ))
          (read ⁻¹' Ioc (mesh T n k:ℝ) (mesh T n (k+1):ℝ)) :=
        (Ioc_disjoint_Ioc_of_le le_rfl).preimage read
      rw [Finset.sum_range_succ,ih (Nat.le_of_succ_le hk),hsplit,
        lintegral_union (hr measurableSet_Ioc) hdis]
      apply congrArg (fun x => (∫⁻ z in read ⁻¹' Ioc (0:ℝ) (mesh T n k:ℝ),
        g (meshIndex T n (read z).toNNReal) z ∂M) + x)
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (hr (measurableSet_Ioc))] with z hz
      have hz' : read z ∈ Ioc (mesh T n k:ℝ) (mesh T n (k+1):ℝ) := hz
      have hpos : 0 < read z := lt_of_le_of_lt (NNReal.coe_nonneg _) hz'.1
      have hi : (read z).toNNReal ∈ Ioc (mesh T n k) (mesh T n (k+1)) := by
        simp only [mem_Ioc]
        rw [← NNReal.coe_lt_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ hpos.le]
        exact hz'
      have hcell : (read z).toNNReal ∈ Ioc 0 T := ⟨Real.toNNReal_pos.mpr hpos,hi.2.trans hkt⟩
      rw [meshIndex_unique hT hcell hi]
  simpa only [mesh_end] using hm (n+1) le_rfl

/-- The exact physical Lebesgue interval and original NNReal time comap
coincide on any positive cell, not only the full clock interval. -/
theorem time_comap_cell (p q : ℝ≥0) (g : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioc (p:ℝ) (q:ℝ), g r) =
      ∫⁻ r in Ioc p q, g (r:ℝ) ∂Unified.Local16.timeMeasure := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (p:ℝ) (q:ℝ) = Ioc p q := by
    ext s; simp
  rw [← he.lintegral_map g,← hpre,← Measure.restrict_map he.measurable measurableSet_Ioc,
    he.map_comap,NNReal.range_coe,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (show Ioc (p:ℝ) (q:ℝ) ⊆ Ici 0 from fun _ hx => (NNReal.coe_nonneg p).trans hx.1.le)]

/-- Exact reflection of the physical time cell, up to the two null
endpoints only. No time enlargement of either filtration is performed. -/
theorem reflect_lintegral_cell (R s t : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioc (R-t) (R-s), g r) =
      ∫⁻ r in Ioc s t, g (R-r) := by
  let f := Homeomorph.subLeft R
  have hmf : MeasurableEmbedding (fun x : ℝ => R-x) := f.measurableEmbedding
  have hmp := (volume : Measure ℝ).measurePreserving_sub_left R
  have he : (fun x : ℝ => R-x) ⁻¹' Ioc (R-t) (R-s) = Ico s t := by
    ext x
    simp only [mem_preimage,mem_Ioc,mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  calc
    _ = ∫⁻ r, g r ∂((Measure.map (fun x : ℝ => R-x) volume).restrict (Ioc (R-t) (R-s))) := by rw [hmp.map_eq]
    _ = ∫⁻ r, g r ∂Measure.map (fun x : ℝ => R-x) (volume.restrict (Ico s t)) := by
      rw [Measure.restrict_map hmf.measurable measurableSet_Ioc,he]
    _ = ∫⁻ r in Ico s t, g (R-r) := hmf.lintegral_map g
    _ = _ := by rw [restrict_Ico_eq_restrict_Ioc]

end G04.Dual.Grid
#print axioms G04.Dual.Grid.mesh_partition_lintegral
#print axioms G04.Dual.Grid.time_comap_cell
#print axioms G04.Dual.Grid.reflect_lintegral_cell
