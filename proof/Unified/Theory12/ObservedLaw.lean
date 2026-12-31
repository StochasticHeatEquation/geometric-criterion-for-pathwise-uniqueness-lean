import Unified.Theory12.Observe

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

theorem continuous_cell {n : ℕ} (hn : 0 < n) :
    Continuous (cellMeasure hn) := by
  have he (v : sites n → ℝ) : cellMeasure hn v = cellMeasure hn (fun j => max 0 (v j)) := by
    apply Subtype.ext
    change volume.withDensity _ = volume.withDensity _
    congr 1
    funext x
    simp only [stair,zeroOutside]
    split
    · rw [max_comm,ENNReal.ofReal_max]
      simp
    · rfl
  apply continuous_iff_continuousAt.mpr
  intro v
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  change Tendsto (fun w => observe g (cellMeasure hn w)) (𝓝 v) (𝓝 (observe g (cellMeasure hn v)))
  have hx (w : sites n → ℝ) : observe g (cellMeasure hn w) =
      ∑ j : sites n, (∫ x in tile n j.val, g x) * max 0 (w j) := by
    rw [he w,observe_cell hn _ (fun j => le_max_left _ _)]
  simp only [hx]
  exact (show Continuous (fun w : sites n → ℝ =>
    ∑ j : sites n, (∫ x in tile n j.val, g x) * max 0 (w j)) by fun_prop).tendsto v

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T ξ γ : ℝ}
  [F.IsRightContinuous] [F.IsComplete P]

theorem gaussian_observable_limit {ι : Type*} [Countable ι]
    {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)]
    (hT : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {X : ι → Lattice Ω} {M : ι → Primitives Ω} {u : ι → ℝ≥0 → Ω → ℝ → ℝ}
    {N : Ω → ι → FiniteMeasure ℝ}
    (h : ∀ i n, CellLaw W (μ i) T ξ γ (X i n) (M i n))
    (hp : ∀ i n, ∀ᵐ ω ∂P, ∀ j, 0 ≤ X i n T.toNNReal ω j)
    (hu : ∀ i, PredictableField F (u i)) (hi : ∀ i, LocallySquareIntegrable P (u i))
    (hl : ∀ i, LocalLine W (μ i) T ξ γ (u i))
    (ht : ∀ i g, LocalPair W (μ i) T ξ γ (u i) (fun ω => N ω i) g)
    {E : Type*} [PseudoMetricSpace E] {ψ : (ι → FiniteMeasure ℝ) → E} (hc : Continuous ψ) :
    TendstoInMeasure P
      (fun n ω => ψ (fun i => cellMeasure (Nat.succ_pos (n+1)) (X i n T.toNNReal ω)))
      atTop (fun ω => ψ (N ω)) := by
  refine joint_weak_in_probability
    (M := fun n ω i => cellMeasure (Nat.succ_pos (n+1)) (X i n T.toNNReal ω))
    (N := N) (fun i j => gaussian_pair_limit hT hξ hg hg' (h i) (hp i) (hu i) (hi i) (hl i)
      (probe j) (ht i (probe j))) hc ?_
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
