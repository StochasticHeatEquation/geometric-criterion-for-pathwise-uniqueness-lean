import Unified.Local16.VectorMax

/-! A first-moment maximal bound using the two variations. The scalar
budget is allowed to be infinite. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E}

theorem vector_large (h : Vector.Pred F H) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    let Q := c.law D hl hu hb T
    let J := Vector.compensated a D.N (fun z => 1+c.field l u z) H
    Q {ω | ∃ t ≤ T, ε < ‖J t ω‖} ≤
      (3 * ∫⁻ z, ‖H z‖ₑ ∂Q.prod ((intensity a).restrict (before T))) / ENNReal.ofReal ε := by
  intro Q J
  have : IsProbabilityMeasure Q := c.law_probability D hl hu hb T
  let b := fun z => 1+c.field l u z
  let M := Q.prod ((intensity a).restrict (before T))
  let U := fun ω => ∫⁻ p in before T, ‖H (ω,p)‖ₑ ∂D.N ω
  let V := fun ω => ∫⁻ p in before T, ‖b (ω,p) • H (ω,p)‖ₑ ∂intensity a
  let f := fun z => ‖b z • H z‖ₑ
  have hp : MarkedPredictable F b := measurable_const.add (c.predictable l hu)
  have hm : Measurable f := (hp.measurable.smul h.measurable).eNorm
  have hn (z) : 0 ≤ b z := by unfold b; linarith [(abs_le.mp (hb z)).1]
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hf : Measurable[F.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => ‖H (p.1.2,p.1.1,p.2)‖ₑ) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.eNorm h
  obtain ⟨hm',he⟩ := bias_lift D hac hp T (fun _ => c.tilted_compensator D hl hu hb T) hf
  have hu' : AEMeasurable U Q := hm'
  have hv : Measurable V := hm.lintegral_prod_right'
  have heq : (∫⁻ ω, U ω ∂Q) = ∫⁻ z, f z ∂M := by
    refine he.trans (lintegral_congr fun z => ?_)
    change ENNReal.ofReal (b z) * ‖H z‖ₑ = ‖b z • H z‖ₑ
    rw [eNorm_smul,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hn z)]
  have heq' : (∫⁻ ω, V ω ∂Q) = ∫⁻ z, f z ∂M := (lintegral_prod _ hm.aemeasurable).symm
  have hle : (∫⁻ ω, (U + V) ω ∂Q) ≤ 3 * ∫⁻ z, ‖H z‖ₑ ∂M := by
    simp only [Pi.add_apply]
    rw [lintegral_add_left' hu',heq,heq',← lintegral_add_left hm,
      ← lintegral_const_mul' _ _ (by norm_num : (3:ℝ≥0∞) ≠ ∞)]
    refine lintegral_mono fun z => ?_
    unfold f
    rw [eNorm_smul,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hn z),← add_mul,
      ← ENNReal.ofReal_add (hn z) (hn z)]
    have hz : b z + b z ≤ 3 := by unfold b; linarith [(abs_le.mp (hb z)).2]
    exact mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal hz) _
  refine le_trans (measure_mono ?_) ((meas_ge_le_lintegral_div (hu'.add hv.aemeasurable)
    (ENNReal.ofReal_ne_zero_iff.mpr hε) ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right hle _))
  rintro ω ⟨t,ht,hw⟩
  have hs : before t ⊆ before T := fun _ hp => le_trans hp ht
  refine le_trans (ENNReal.ofReal_le_ofReal hw.le) ?_
  rw [ofReal_norm]
  unfold J Vector.compensated
  exact eNorm_sub_le.trans (add_le_add
    ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set hs))
    ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_set hs)))

end Unified.Local16.Control
