import Unified.Local16.VectorUCP

/-! Construction of the compensated L² integral by positive-amplitude
truncations. No first-moment condition on the kernel is imposed. -/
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

theorem vector_small (h : Vector.Pred F H) (T : ℝ≥0)
    (hi : Integrable (fun z => ‖H z‖^2)
      ((c.law D hl hu hb T).prod ((intensity a).restrict (before T)))) :
    let Q := c.law D hl hu hb T
    let M := Q.prod ((intensity a).restrict (before T))
    let X := fun n => Vector.compensated a D.N (fun z => 1+c.field l u z) (Vector.cut H n)
    ∃ J : ℝ≥0 → Ω → E, (∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ ω ∂Q, TendstoUniformlyOn (fun n t => X (φ n) t ω) (fun t => J t ω) atTop (Iic T)) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => Q {ω | ∃ t ≤ T, ε < ‖X n t ω - J t ω‖}) atTop (𝓝 0) ∧
        Q {ω | ∃ t ≤ T, ε < ‖J t ω‖} ≤
          ENNReal.ofReal (3/2 * ∫ z, ‖H z‖^2 ∂M) / ENNReal.ofReal ε ^ 2 := by
  intro Q M X
  have hc : Vector.UniformCauchy Q T X := fun _ hε => c.vector_cauchy D hl hu hb h T hi hε
  obtain ⟨J,⟨φ,hφ,hJ⟩,hu'⟩ := Vector.exists_ucp hc
  refine ⟨J,⟨φ,hφ,hJ⟩,fun ε hε => ⟨hu' ε hε,?_⟩⟩
  obtain ⟨h₁,h₂⟩ := Vector.cut_energy h hi
  apply Vector.max_limit _ (fun n => c.vector_max D hl hu hb (Vector.cut_pred h (φ n)) T hε
    (Vector.cut_one h hi (φ n)) (h₁ (φ n)))
    (ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal ((h₂.comp hφ).const_mul (3/2:ℝ)))
      (Or.inr (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hε))))
  filter_upwards [hJ] with ω hw t ht
  exact hw.tendsto_at ht

end Unified.Local16.Control
