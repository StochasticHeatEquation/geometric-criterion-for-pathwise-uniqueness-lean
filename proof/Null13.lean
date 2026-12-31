import Count13
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000
open Unified.Stable Unified.Local16
variable [IsProbabilityMeasure μ] [F.IsRightContinuous] [F.IsComplete μ]
    {b : Unified.Stable.Index} {N : Unified.Stable.MarkedPRM b μ F}

theorem null_measure_iff (m : FiniteMeasure ℝ) :
    ((m.mass:ℝ) = 0) ↔ (m : Measure ℝ) = 0 := by
  rw [← Measure.measure_univ_eq_zero,← FiniteMeasure.ennreal_mass]
  simp only [NNReal.coe_eq_zero,ENNReal.coe_eq_zero]

theorem time_lift {Q : ℝ≥0 → Prop}
    (h : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), Q s.toNNReal) :
    ∀ᵐ s ∂(volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ), Q s := by
  have g := (ae_restrict_iff' measurableSet_Ioi).mp h
  have emb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding NNReal.isClosedEmbedding_coe.isClosed_range.measurableSet
  rw [ae_iff,emb.comap_apply]
  suffices z : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ((↑) : ℝ≥0 → ℝ) '' {s | ¬ Q s} by
    rw [ae_iff] at z
    simp only [not_not,ofPred_mem_eq] at z
    exact z
  have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by simp [ae_iff]
  filter_upwards [g,h0] with t ht h0
  rintro ⟨s,hs,rfl⟩
  have e := ht (lt_of_le_of_ne s.2 (Ne.symm h0))
  rw [Real.toNNReal_coe] at e
  exact hs e

theorem prior_zero (path : Unified.Paths.PathData μ F α ν X u) :
    ∀ᵐ o ∂μ, ∀ᵐ t ∂(volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ),
      0 < t ∧ ∀ᵐ y ∂(volume : Measure ℝ), prior X o t = 0 → u t o y = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod path.leftDensity] with o ho
  apply time_lift
  filter_upwards [ho,ae_restrict_mem measurableSet_Ioi] with t h ht
  refine ⟨Real.toNNReal_pos.mpr ht,?_⟩
  by_cases e : prior X o t.toNNReal = 0
  · have z := (null_measure_iff _).mp e
    rw [h] at z
    have g : ac (field u (t,o)) = 0 := by
      simpa only [ac,field,Unified.Paths.densityMeasure,ENNReal.ofReal_coe_nnreal] using z
    have mf : Measurable (field u (t,o)) :=
      (actual_meas path.predictable).comp (measurable_const.prodMk measurable_id)
    filter_upwards [density_zero _ mf (fun y => (u t.toNNReal o y).2) g] with y hy
    exact fun _ => NNReal.coe_eq_zero.mp hy
  exact Eventually.of_forall fun y h => (e h).elim

theorem err_zero (path : Unified.Paths.PathData μ F α ν X u)
    {H : ℝ≥0 × Ω → ℝ} (hm : Measurable[F.predictable] H)
    (he : ∀ᵐ o ∂μ, ∀ s : ℝ≥0, 0 < s → H (s,o) = Real.exp (-prior X o s)) :
    (μ.prod (intensity b)) (err u H) = 0 := by
  have me : MeasurableSet (err u H) := by
    have hp := (err_pred path.predictable hm).measurable
    convert hp (measurableSet_singleton (1:ℝ)) using 1
    ext p
    by_cases e : p ∈ err u H <;> simp [e]
  suffices h : ∀ᵐ p ∂μ.prod (intensity b), p ∉ err u H by simpa [ae_iff] using h
  apply (Measure.ae_prod_iff_ae_ae me.compl).mpr
  filter_upwards [he,prior_zero path] with o ho h0
  have m : MeasurableSet {p : Mark | (o,p) ∉ err u H} := measurable_prodMk_left me.compl
  unfold intensity
  apply (Measure.ae_prod_iff_ae_ae m).mpr
  filter_upwards [h0] with t ht
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht.2] with q hq
  intro e
  obtain ⟨e1,e2⟩ := e
  have ev : Real.exp (-prior X o t) = 1 := (ho t ht.1).symm.trans e1
  have hh : -prior X o t = 0 := Real.exp_injective (ev.trans Real.exp_zero.symm)
  exact e2 (hq (neg_eq_zero.mp hh))
