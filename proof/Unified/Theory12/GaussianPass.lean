import Unified.Theory12.TimeSlice
import Unified.Theory12.BackwardTime
import Unified.Theory12.ObservedLaw

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

variable {W : WhiteNoise P F}

variable {T ξ γ t : ℝ} {μ : FiniteMeasure ℝ}
    {v : Paths.Field Ω} {N : Paths.Process Ω}

/-- The tested equation at the specified time follows from interior reads,
the product-measure density convention and continuity of the measure paths. -/
theorem terminal_from_slices (hT : 0 < T) (h : Paths.PathData P F 2 μ N v)
    (hi : MemLp (burn T ξ γ (realField v)) 2 (planeNoise P))
    (hl : lineMild W μ T ξ γ (realField v)) (g : ℝ →ᵇ ℝ) :
    Reads W (fun ω => observe g (N T.toNNReal ω) - heatAverage μ T g)
      (weightedBurn (lineTest T g) T ξ γ (realField v)) := by
  obtain ⟨s,hs,he⟩ := approach_time hT (line_slices hT h hi hl g)
  have ht := fun n => (he n).1
  have hm := burn_meas T ξ γ (real_pred h.predictable)
  refine reads_dominated (fun n => (he n).2) ?_
    (((line_meas T g).comp (show Measurable (fun z : ℝ × Ω × ℝ =>
      (z.1,z.2.2)) by fun_prop)).mul hm) (hi.norm.const_mul ‖g‖) ?_ ?_
  · have hc : Continuous (observe g) :=
      FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id g
    filter_upwards [h.gaussian rfl] with ω hw
    exact (((hc.comp hw).comp (show Continuous Real.toNNReal by fun_prop)).continuousAt.tendsto.comp hs).sub
      (heat_average_time μ hT hs ht g)
  · intro n z
    rw [weightedBurn,norm_mul]
    exact mul_le_mul_of_nonneg_right (line_bound _ _ _) (norm_nonneg _)
  · intro z
    exact (line_test_time hs (fun n => (ht n).2) g (z.1,z.2.2)).mul_const _

variable [F.IsRightContinuous] [F.IsComplete P]

theorem gaussian_path_pair (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {X : Lattice Ω} {M : Primitives Ω} (h : ∀ n, CellLaw W μ T ξ γ (X n) (M n))
    (hp : ∀ n, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X n T.toNNReal ω j)
    (hd : Paths.PathData P F 2 μ N v) (hi : LocallySquareIntegrable P (realField v))
    (hl : LocalLine W μ T ξ γ (realField v)) (g : ℝ →ᵇ ℝ) :
    TendstoInMeasure P (fun n ω => observe g
      (cellMeasure (Nat.succ_pos (n+1)) (X n T.toNNReal ω)))
      atTop (fun ω => observe g (N T.toNNReal ω)) := by
  have hu := real_pred hd.predictable
  obtain ⟨hf,hx,he⟩ := gaussian_field_limit hT hξ hg hg' h hu hi hl
  have hm : Measurable (fun z : ℝ × Ω × ℝ => (z.1,z.2.2)) := by fun_prop
  have hb := burn_L2 hξ hg hg' hf
  exact reads_limit ((factor_limit μ hT g).comp (tendsto_add_atTop_nat 2))
    (fun n => grid_test_read (h n) hT (hp n) g)
    (terminal_from_slices hT hd hb (unstop_line hT hξ hg hg' hu hf hl) g)
    (test_varying_succ T g hm hb (fun n => site_moment (h n) (Nat.succ_pos _))
      (burn_limit hξ hg hg' hf hx he))

theorem gaussian_path_observable {ι : Type*} [Countable ι]
    {μ : ι → FiniteMeasure ℝ}
    (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {X : ι → Lattice Ω} {M : ι → Primitives Ω} {v : ι → Paths.Field Ω}
    {N : ι → Paths.Process Ω}
    (h : ∀ i n, CellLaw W (μ i) T ξ γ (X i n) (M i n))
    (hp : ∀ i n, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X i n T.toNNReal ω j)
    (hd : ∀ i, Paths.PathData P F 2 (μ i) (N i) (v i))
    (hi : ∀ i, LocallySquareIntegrable P (realField (v i)))
    (hl : ∀ i, LocalLine W (μ i) T ξ γ (realField (v i)))
    {E : Type*} [PseudoMetricSpace E] {ψ : (ι → FiniteMeasure ℝ) → E} (hc : Continuous ψ) :
    TendstoInMeasure P
      (fun n ω => ψ (fun i => cellMeasure (Nat.succ_pos (n+1)) (X i n T.toNNReal ω)))
      atTop (fun ω => ψ (fun i => N i T.toNNReal ω)) := by
  refine joint_weak_in_probability
    (M := fun n ω i => cellMeasure (Nat.succ_pos (n+1)) (X i n T.toNNReal ω))
    (N := fun ω i => N i T.toNNReal ω)
    (fun i j => gaussian_path_pair hT hξ hg hg' (h i) (hp i) (hd i) (hi i) (hl i) (probe j))
    hc ?_
  intro n
  have hm : Measurable (fun ω i => X i n T.toNNReal ω) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    exact (Measurable.mono ((h i n).pred j) (predictable_le_ambient F) le_rfl).comp
      (measurable_const.prodMk measurable_id)
  have hd : Continuous (fun v : ι → sites (n+2) → ℝ =>
      ψ (fun i => cellMeasure (Nat.succ_pos (n+1)) (v i))) :=
    hc.comp (continuous_pi fun i => (continuous_cell _).comp (continuous_apply i))
  exact (hd.comp_stronglyMeasurable hm.stronglyMeasurable).aestronglyMeasurable

end Unified.Theory12
