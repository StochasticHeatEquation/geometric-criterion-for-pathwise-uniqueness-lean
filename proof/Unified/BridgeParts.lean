import Unified.BridgeVersion
import Unified.BridgeVariation
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

theorem LocalCost.parts (hg : LocalCost a P g) (h : MarkedPredictable F g) :
    ∃ f v : Ω × Point → ℝ, g = f + v ∧ MarkedPredictable F f ∧ MarkedPredictable F v ∧
      (∀ T : ℝ≥0, ∀ᵐ ω ∂P, (∫⁻ p in {q : Point | q.1 ≤ T}, ‖f (ω,p)‖ₑ ^ 2 ∂intensity a) < ∞) ∧
      LocalOne a P v := by
  let E := {z : Ω × Point | ‖g z‖ₑ ^ 2 ≤ ‖g z‖ₑ}
  have he : MeasurableSet[F.predictable.prod inferInstance]
      {p : (ℝ≥0 × Ω) × ℝ × ℝ | (p.1.2,p.1.1,p.2) ∈ E} := by
    unfold MarkedPredictable at h
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurableSet_le (h.eNorm.pow_const 2) h.eNorm
  refine ⟨E.indicator g,Eᶜ.indicator g,?_,Measurable.indicator h he,Measurable.indicator h he.compl,?_,?_⟩
  · ext z
    by_cases hz : z ∈ E <;> simp [hz]
  · intro T
    filter_upwards [hg T] with ω hw
    refine lt_of_le_of_lt (lintegral_mono ?_) hw
    intro p
    by_cases hp : (ω,p) ∈ E
    · simp only [indicator_of_mem hp]
      exact le_min le_rfl hp
    · simp [hp]
  · intro T
    filter_upwards [hg T] with ω hw
    refine lt_of_le_of_lt (lintegral_mono ?_) hw
    intro p
    by_cases hp : (ω,p) ∈ E
    · simp [hp]
    · simp only [indicator_of_mem (mem_compl hp)]
      exact le_min (le_of_not_ge hp) le_rfl
end Unified.Stable
