import Unified.Theory05.ShiftLocal
import Unified.TailGCoords

noncomputable section
namespace Theory05.Walsh.Shift
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {ι : Type*} {H : ℝ≥0 → Ω → ℝ → E} {K : Field Ω}
  {M N : ℝ≥0 → Ω → E}

namespace Vector

def product (H : ℝ≥0 → Ω → ℝ → E) (K : Field Ω) (ω : Ω) (z : ℝ × ℝ) : E :=
  readAt K ω z • H z.1.toNNReal ω z.2

theorem coordinate_local (b : HilbertBasis ι ℝ E)
    (lh : ∀ t, ∀ᵐ ω ∂P, Tail.energy H t ω ≠ ∞) (i : ι) :
    LocallySquareIntegrable P (Tail.component b H i) := by
  intro t
  filter_upwards [lh t] with ω h
  rw [← Tail.scalar_energy]
  have hl := Tail.clock_mono (by norm_num : (0:ℝ) ≤ 2)
    (Tail.component_le (H := H) b i) 0 t ω
  rw [Tail.clock_two,Tail.clock_two] at hl
  exact ne_top_of_le_ne_top h hl

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] in
theorem norm_local (lh : ∀ t, ∀ᵐ ω ∂P, Tail.energy H t ω ≠ ∞) :
    LocallySquareIntegrable P (fun t ω x => ‖H t ω x‖) := by
  intro t
  filter_upwards [lh t] with ω h
  rw [← Tail.scalar_energy]
  simpa only [Tail.energy,eNorm_norm] using h

theorem product_paths (ph : Tail.Pred F H)
    (lh : ∀ t, ∀ᵐ ω ∂P, Tail.energy H t ω ≠ ∞)
    (pk : PredictableField F K) (lk : LocallySquareIntegrable P K) :
    ∀ᵐ ω ∂P, ∀ t, Integrable (product H K ω) (slab t) := by
  have pn : PredictableField F (fun t ω x => ‖H t ω x‖) :=
    ph.comp (f := fun x => ‖x‖) measurable_norm
  filter_upwards [integrable_paths pn pk (norm_local lh) lk] with ω hi t
  have hm : Measurable (fun z : ℝ × ℝ => H z.1.toNNReal ω z.2) :=
    ph.meas.comp (measurable_const.prodMk measurable_id)
  refine (hi t).mono ((read_meas pk ω).smul hm).aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by
    simp only [product,readAt,norm_smul,norm_mul,norm_norm,mul_comm,le_refl]

omit m [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem read_product (b : HilbertBasis ι ℝ E) {t : ℝ≥0} {ω : Ω}
    (hi : Integrable (product H K ω) (slab t)) (i : ι) :
    ⟪b i, ∫ z, product H K ω z ∂slab t⟫_ℝ = cov (Tail.component b H i) K t ω := by
  rw [← integral_inner hi]
  exact integral_congr_ae (ae_of_all _ fun z => by
    simp only [product,readAt,Tail.component,inner_smul_right,mul_comm])

end Vector
end Theory05.Walsh.Shift
