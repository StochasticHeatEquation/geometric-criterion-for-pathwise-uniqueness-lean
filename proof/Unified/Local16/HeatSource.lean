import Unified.Local16.HeatSemigroup
import Unified.Local16.HeatBias
import Unified.Local16.WeightedDamp

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Conv Volterra SheTheorem

theorem time_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ≥0) (f : ℝ≥0 → E) :
    (∫ s in Ioc 0 T, f s ∂timeMeasure) = ∫ s in Ioc (0:ℝ) T, f s.toNNReal := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hp : NNReal.toReal ⁻¹' Ioc (0:ℝ) T = Ioc 0 T := by ext; simp
  have h := he.setIntegral_map (μ := timeMeasure) (fun s => f s.toNNReal) (Ioc (0:ℝ) T)
  have hsub : Ioc (0:ℝ) T ⊆ Ici (0:ℝ) := fun _ h => h.1.le
  rw [timeMeasure,he.map_comap,NNReal.range_coe,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left hsub,hp] at h
  simpa only [Real.toNNReal_coe] using h.symm

def forcing (c : Control a) (T : ℝ≥0) (u : Paths.Field Ω) (ω : Ω) (q : Plane) :=
  (Ioc (0:ℝ) T).indicator (fun s => c.spatial u (fun _ => 1) ω s.toNNReal q.2) q.1

theorem forcing_meas (c : Control a) (hu : Paths.PredictableField F.predictable u)
    (T : ℝ≥0) (ω : Ω) : Measurable (c.forcing T u ω) := by
  have h : F.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun A hA => (measurableSet_singleton _).prod (F.le _ A hA))
      (fun i A hA => measurableSet_Ioi.prod (F.le i A hA))
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono h le_rfl) le_rfl
  have hs : Measurable (fun p : Plane => (u p.1.toNNReal ω p.2 : ℝ)) :=
    measurable_coe_nnreal_real.comp (hm.comp (((measurable_real_toNNReal.comp measurable_fst).prodMk
      (measurable_const (a := ω))).prodMk measurable_snd))
  unfold forcing spatial
  simp only [indicator,one_mul]
  exact Measurable.ite (measurableSet_Ioc.preimage measurable_fst)
    (Measurable.ite (measurableSet_le hs measurable_const)
      (((c.measurable.comp measurable_snd).mul hs).div_const _) measurable_const) measurable_const

theorem forcing_int (c : Control a) (hu : Paths.PredictableField F.predictable u)
    (T : ℝ≥0) (ω : Ω) : Integrable (c.forcing T u ω) volume := by
  let S := Ioc (0:ℝ) T ×ˢ c.S
  have hm : MeasurableSet S := measurableSet_Ioc.prod c.support_meas
  have hf : volume S ≠ ∞ := by
    rw [Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod,Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top c.finite
  have hi : Integrable (S.indicator (fun _ => c.K*c.N/c.δ)) volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  refine hi.mono' (c.forcing_meas hu T ω).aestronglyMeasurable ?_
  filter_upwards with q
  have hK := (abs_nonneg _).trans (c.bounded 0)
  have hN := c.height
  have hd := c.duration
  by_cases hs : q.1 ∈ Ioc (0:ℝ) T
  · by_cases hy : q.2 ∈ c.S
    · rw [indicator_of_mem (show q ∈ S from ⟨hs,hy⟩),forcing,indicator_of_mem hs,spatial,one_mul]
      split_ifs with hx
      · rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hd,abs_of_nonneg (NNReal.coe_nonneg _)]
        exact div_le_div_of_nonneg_right (mul_le_mul (c.bounded _) hx (NNReal.coe_nonneg _) hK) hd.le
      · rw [norm_zero]; positivity
    · have hz : c.A q.2 = 0 := not_ne_iff.mp fun h => hy (c.support h)
      simp [S,forcing,spatial,hs,hy,hz]
  · simp [S,forcing,hs]

private theorem source_integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : Plane → ℝ} (hi : Integrable f volume) {H : ℝ≥0 → ℝ → E}
    (h : Measurable (Function.uncurry H)) (hb : ∃ B : ℝ, ∀ s y, ‖H s y‖ ≤ B) :
    Integrable (fun q : Plane => f q • H q.1.toNNReal q.2) volume := by
  obtain ⟨B,hB⟩ := hb
  have hm : Measurable (fun q : Plane => H q.1.toNNReal q.2) :=
    h.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  exact hi.smul_bdd B hm.aestronglyMeasurable (ae_of_all _ fun q => hB _ _)

private theorem plane_fubini {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Plane → E} (h : Integrable f volume) :
    (∫ q, f q) = ∫ s, ∫ y, f (s,y) := by
  rw [Measure.volume_eq_prod ℝ ℝ] at h ⊢
  exact integral_prod _ h

theorem forcing_formula (c : Control a) (hu : Paths.PredictableField F.predictable u)
    (T : ℝ≥0) (ω : Ω) :
    Integrable (fun q : Plane => c.forcing T u ω q • atom T q.1.toNNReal q.2) volume ∧
    c.heatDrift T u T ω = ∫ q : Plane, c.forcing T u ω q • atom T q.1.toNNReal q.2 := by
  have hi := source_integrable (c.forcing_int hu T ω) (measurable_atom T) (atom_bdd T)
  refine ⟨hi,?_⟩
  rw [plane_fubini hi,heatDrift,time_strip,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ Ioc (0:ℝ) T <;> simp [hs,forcing]

end Unified.Local16.Control
