import Bare.Recovery

open MeasureTheory Set Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted Filter
open scoped NNReal ENNReal Topology CompactlySupported BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {v : Paths.Field Ω}

def height (v : Paths.Field Ω) (ω : Ω) (z : ℝ × ℝ) := (field v ω z : ℝ)

def flowPair (v : Paths.Field Ω) (g : ℝ → ℝ) (ω : Ω) (t : ℝ≥0) :=
  ∫ z, height v ω z * g z.2 ∂horizon t

theorem height_meas (hv : Paths.PredictableField F.predictable v) :
    Measurable (Function.uncurry (height v)) :=
  NNReal.continuous_coe.measurable.comp (field_measurable F hv)

theorem height_int (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v) :
    ∀ᵐ ω ∂P, ∀ t, Integrable (height v ω) (horizon t) := by
  filter_upwards [hl] with ω hw t
  have hm : Measurable (height v ω) := (height_meas hv).comp measurable_prodMk_left
  refine ⟨hm.aestronglyMeasurable,?_⟩
  simp only [HasFiniteIntegral,height,Real.eNorm_of_nonneg (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal]
  exact (hw t).1

theorem flow_meas (hv : Paths.PredictableField F.predictable v) {g : ℝ → ℝ}
    (hg : Measurable g) (t : ℝ≥0) : Measurable[F t] (fun ω => flowPair v g ω t) := by
  let : MeasurableSpace Ω := F t
  let p : ℝ → Iic t := fun s => ⟨min s.toNNReal t,min_le_right s.toNNReal t⟩
  have hp : Measurable p := (measurable_real_toNNReal.min measurable_const).subtype_mk
  have hm : Measurable (fun z : Ω × ℝ × ℝ => v (p z.2.1).val z.1 z.2.2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hu : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => v z.1.1 z.1.2 z.2) := hv
    exact hu.comp (((measurable_inclusion_predictable (𝓕:=F) (i:=t)).comp
      ((hp.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))
  have h' := ((NNReal.continuous_coe.measurable.comp hm).mul
    (hg.comp (measurable_snd.comp measurable_snd))).stronglyMeasurable.integral_prod_right' (ν:=horizon t)
  convert h'.measurable using 1
  funext ω
  apply integral_congr_ae
  have hmem : ∀ᵐ z ∂horizon t, z.1 ∈ Ioc 0 (t:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hmem] with z hz
  simp [p,min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hz.2),height,field]

omit m in
theorem flow_integral {g : ℝ → ℝ} {ω : Ω} {B : ℝ} (hg : Measurable g)
    (hb : ∀ y, ‖g y‖ ≤ B) (hi : ∀ t, Integrable (height v ω) (horizon t)) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ => ∫ y, (v s.toNNReal ω y : ℝ)*g y) (Ioc 0 (t:ℝ)) ∧
    flowPair v g ω t = ∫ s in Ioc 0 (t:ℝ), ∫ y, (v s.toNNReal ω y : ℝ)*g y := by
  have h := (hi t).mul_bdd (hg.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun z => hb z.2)
  exact ⟨h.integral_prod_left,integral_prod _ h⟩

omit m in
theorem flow_cont {g : ℝ → ℝ} {ω : Ω} {B : ℝ} (hg : Measurable g)
    (hb : ∀ y, ‖g y‖ ≤ B) (hi : ∀ t, Integrable (height v ω) (horizon t)) :
    Continuous (flowPair v g ω) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let T := t + 1
  have h := (flow_integral hg hb hi T).1
  rw [← integrableOn_Icc_iff_integrableOn_Ioc] at h
  have hc := intervalIntegral.continuousOn_primitive h
  have hv := hc (t:ℝ) (show (t:ℝ) ∈ Icc 0 (T:ℝ) from ⟨t.val_nonneg,by simp [T]⟩)
  have ht : Tendsto (fun r : ℝ≥0 => (r:ℝ)) (𝓝 t) (𝓝[Icc 0 (T:ℝ)] (t:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨NNReal.continuous_coe.continuousAt,?_⟩
    filter_upwards [gt_mem_nhds (show t < T by unfold T; simp)] with r hr
    exact ⟨r.val_nonneg,NNReal.coe_le_coe.mpr hr.le⟩
  rw [ContinuousAt,(flow_integral hg hb hi t).2]
  exact (hv.tendsto.comp ht).congr' (Eventually.of_forall fun r => (flow_integral hg hb hi r).2.symm)
end SHEClosed.Actual
