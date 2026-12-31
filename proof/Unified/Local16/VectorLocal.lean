import Unified.Local16.VectorWindow

/-! Local construction with only almost-sure clock finiteness.
Cauchy convergence uses the capped spent cost, not its first moment. -/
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

theorem vector_local (h : Vector.Pred F H)
    (hi : LocalCost a P (fun z => ‖H z‖)) (T : ℝ≥0) :
    let Q := c.law D hl hu hb T
    let X := fun n => Vector.compensated a D.N (fun z => 1+c.field l u z) (Vector.thin a H n)
    Vector.UniformCauchy Q T X := by
  intro Q X ε hε
  have : IsProbabilityMeasure Q := c.law_probability D hl hu hb T
  have hc : LocalCost a Q (fun z => ‖H z‖) := fun t => (c.law_ae D hl hu hb T).mpr (hi t)
  have hw := Vector.thin_approx a h
  have hr := risk_tendsto hc hw hw T
  have hp := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  have hupp := hr.add ((ENNReal.Tendsto.div_const
    (ENNReal.Tendsto.const_mul hr (Or.inr (by norm_num : (2:ℝ≥0∞) ≠ ∞)))
    (Or.inr (pow_ne_zero 2 hp))).add (ENNReal.Tendsto.div_const
      (ENNReal.Tendsto.const_mul hr (Or.inr (by norm_num : (3:ℝ≥0∞) ≠ ∞))) (Or.inr hp)))
  simp only [ENNReal.zero_div,mul_zero,add_zero] at hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp (fun _ => zero_le) ?_
  intro p
  have h₁ := Vector.thin_pred a h p.1
  have h₂ := Vector.thin_pred a h p.2
  have hv (n) := Vector.one_of_dom (Q := Q) (Vector.thin_pred a h n) (hw.finite n)
    (fun z => le_abs_self _) T
  refine le_trans (measure_mono_ae ?_) (c.vector_gate D hl hu hb (Vector.pred_sub h₁ h₂)
    ((hw.finite p.1).sub (hw.finite p.2)) (Vector.thin_diff a H p.1 p.2) T hε)
  filter_upwards [c.vector_sub D hl hu hb h₁ h₂ T (hv _) (hv _)] with ω hw'
  rintro ⟨t,ht,hgt⟩
  exact ⟨t,ht,by rw [hw' t ht]; exact hgt⟩

end Unified.Local16.Control
