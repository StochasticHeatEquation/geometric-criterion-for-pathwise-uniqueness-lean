import Unified.Local16.VectorRaw

/-! Original L¹ intensity control under the terminal law implies pathwise
integrability against both the original random measure and its tilted charge. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {H : Ω × Point → E}

omit [CompleteSpace E] in
theorem vector_one (h : Vector.Pred F H) (T : ℝ≥0)
    (hi : Integrable H ((c.law D hl hu hb T).prod ((intensity a).restrict (before T)))) :
    let Q := c.law D hl hu hb T
    let b := fun z => 1 + c.field l u z
    ∀ᵐ ω ∂Q, IntegrableOn (fun p => H (ω,p)) (before T) (D.N ω) ∧
      IntegrableOn (fun p => b (ω,p) • H (ω,p)) (before T) (intensity a) := by
  intro Q b
  have : IsProbabilityMeasure Q := c.law_probability D hl hu hb T
  let M := Q.prod ((intensity a).restrict (before T))
  have hp : MarkedPredictable F b := measurable_const.add (c.predictable l hu)
  have hm := (hp.measurable.smul h.measurable).aestronglyMeasurable (μ := M)
  have hn (z) : 0 ≤ b z := by unfold b; linarith [(abs_le.mp (hb z)).1]
  have hi' : Integrable (fun z => b z • H z) M := by
    refine (hi.norm.const_mul (3/2:ℝ)).mono' hm (ae_of_all _ fun z => ?_)
    rw [norm_smul,Real.norm_of_nonneg (hn z)]
    exact mul_le_mul_of_nonneg_right (by unfold b; linarith [(abs_le.mp (hb z)).2]) (norm_nonneg _)
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  have hf : Measurable[F.predictable.prod inferInstance]
      (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => ‖H (p.1.2,p.1.1,p.2)‖ₑ) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.eNorm h
  obtain ⟨hm',he⟩ := bias_lift D hac hp T (fun _ => c.tilted_compensator D hl hu hb T) hf
  have hfin : (∫⁻ ω, ∫⁻ p in before T, ‖H (ω,p)‖ₑ ∂D.N ω ∂Q) < ∞ := by
    refine he.trans_lt ?_
    have hx : ∀ z, ENNReal.ofReal (b z) * ‖H z‖ₑ = ‖b z • H z‖ₑ := by
      intro z
      rw [eNorm_smul,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hn z)]
    exact (lintegral_congr hx).trans_lt hi'.hasFiniteIntegral
  filter_upwards [ae_lt_top' hm' hfin.ne,hi'.prod_right_ae] with ω hw hv
  exact ⟨⟨(h.measurable.comp measurable_prodMk_left).aestronglyMeasurable,hw⟩,hv⟩

end Unified.Local16.Control
