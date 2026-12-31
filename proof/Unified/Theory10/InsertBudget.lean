import Unified.Theory10.InsertInput

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
namespace Inserts
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) {i j : Fin n} {ω : Ω} {B : ℝ≥0}

variable (P : Measure Ω) [IsFiniteMeasure P]

/-- The sum of all clipped masses has a deterministic bound, with no
integrability hypothesis on any of the original masses. -/
theorem square_budget (B : ℝ≥0) :
    MemLp (fun ω => ((∑ i, ((I.limit B).mass i ω).mass : ℝ≥0) : ℝ)) 2 P := by
  have hm : Measurable fun ω => ∑ i, ((I.limit B).mass i ω).mass :=
    Finset.measurable_fun_sum _ fun i _ => mass_known.comp
      (((I.limit B).known i).mono ((I.limit B).stop i).measurableSpace_le le_rfl)
  refine MemLp.of_bound hm.coe_nnreal_real.aestronglyMeasurable (B : ℝ) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast I.budget B ω

theorem square_used (B t : ℝ≥0) :
    MemLp (fun ω => ((I.limit B).used t ω : ℝ)) 2 P := by
  have hm := ((I.limit B).used_known t).mono (F.le t) le_rfl
  refine MemLp.of_bound hm.coe_nnreal_real.aestronglyMeasurable (B : ℝ) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (by positivity),I.used_limit]
  exact_mod_cast min_le_right (I.used t ω) B

theorem earlier_layer {C : ℝ≥0} (h : B ≤ C)
    (G : Ω → ℝ × ℝ → ℝ) (flow : WithTop ℝ≥0 → FiniteMeasure ℝ → ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) (ht : (p.1.toNNReal : WithTop ℝ≥0) ≤ I.hit B ω) :
    beforeInput (I.limit B) G flow ω p = beforeInput (I.limit C) G flow ω p :=
  (I.input_eq G flow p ht).trans (I.input_eq G flow p (ht.trans (I.hit_mono h ω))).symm

theorem read_layer {C t : ℝ≥0} (h : B ≤ C) (φ : WithTop ℝ≥0 → FiniteMeasure ℝ → ℝ)
    (ht : (t : WithTop ℝ≥0) < I.hit B ω) :
    impulseRead t (I.limit B) φ ω = impulseRead t (I.limit C) φ ω :=
  (I.read_before φ ht).trans (I.read_before φ (ht.trans_le (I.hit_mono h ω))).symm

end Inserts
end Unified.Theory10
