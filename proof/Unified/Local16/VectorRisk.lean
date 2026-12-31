import Unified.Local16.VectorScale

/-! Construction and maximal bound for a locally integrable marked cost.
The same limit works simultaneously for every threshold. -/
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

theorem vector_risk (h : Vector.Pred F H)
    (hi : LocalCost a P (fun z => ‖H z‖)) (T : ℝ≥0) :
    let Q := c.law D hl hu hb T
    let X := fun n => Vector.compensated a D.N (fun z => 1+c.field l u z) (Vector.thin a H n)
    ∃ J : ℝ≥0 → Ω → E, (∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ ω ∂Q, TendstoUniformlyOn (fun n t => X (φ n) t ω) (fun t => J t ω) atTop (Iic T)) ∧
      ∀ r : ℝ, 0 < r →
        Tendsto (fun n => Q {ω | ∃ t ≤ T, r < ‖X n t ω - J t ω‖}) atTop (𝓝 0) ∧
        Q {ω | ∃ t ≤ T, r < ‖J t ω‖} ≤ 15 * risk a Q (fun z => ‖H z‖ / r) T := by
  intro Q X
  obtain ⟨J,⟨φ,hφ,hJ⟩,hu'⟩ := Vector.exists_ucp (c.vector_local D hl hu hb h hi T)
  refine ⟨J,⟨φ,hφ,hJ⟩,fun r hr => ⟨hu' r hr,?_⟩⟩
  apply Vector.max_limit _ (fun n => c.vector_scale D hl hu hb h T hr (φ n)) tendsto_const_nhds
  filter_upwards [hJ] with ω hw t ht
  exact hw.tendsto_at ht

end Unified.Local16.Control
