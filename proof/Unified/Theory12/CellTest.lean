import Unified.Theory12.GridLaw

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

open scoped Matrix
variable {n : ℕ}

theorem stair_integrable (hn : 0 < n) (v : sites n → ℝ) : Integrable (stair v) := by
  rw [show stair v = fun x => ∑ j : sites n, (tile n j.val).indicator (fun _ => v j) x by
    ext; exact (step_single hn _ _).symm]
  refine integrable_finsetSum _ fun j _ => ?_
  rw [integrable_indicator_iff (show MeasurableSet (tile n j.val) from measurableSet_Ico)]
  exact integrableOn_const (by unfold tile; finiteness)

def cellMeasure (hn : 0 < n) (v : sites n → ℝ) : FiniteMeasure ℝ :=
  ⟨volume.withDensity (fun x => ENNReal.ofReal (stair v x)),
    isFiniteMeasure_withDensity_ofReal (stair_integrable hn v).2⟩

theorem cell_integral (hn : 0 < n) (v : sites n → ℝ) (g : ℝ →ᵇ ℝ) :
    (∫ x, stair v x * g x) = ∑ j : sites n, (∫ x in tile n j.val, g x) * v j := by
  have eq (x : ℝ) : stair v x * g x =
      ∑ j : sites n, (tile n j.val).indicator (fun x => g x * v j) x := by
    rw [← step_single hn v, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hx : x ∈ tile n j.val <;> simp [hx, mul_comm]
  have hi (j : sites n) : Integrable ((tile n j.val).indicator (fun x => g x * v j)) := by
    rw [integrable_indicator_iff (show MeasurableSet (tile n j.val) from measurableSet_Ico)]
    exact ((integrableOn_const (C := v j) (by unfold tile; finiteness)).bdd_mul
      g.continuous.aestronglyMeasurable (ae_of_all _ g.norm_coe_le_norm))
  simp_rw [eq]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [integral_indicator (show MeasurableSet (tile n j.val) from measurableSet_Ico),
      integral_mul_const]

theorem observe_cell (hn : 0 < n) (v : sites n → ℝ) (hv : ∀ j, 0 ≤ v j) (g : ℝ →ᵇ ℝ) :
    observe g (cellMeasure hn v) = ∑ j : sites n, (∫ x in tile n j.val, g x) * v j := by
  have hm : Measurable (stair v) :=
    (measurable_of_countable (zeroOutside (sites n) v)).comp
      (show Measurable (cell n) by unfold cell; apply Measurable.floor; fun_prop)
  change (∫ x, g x ∂volume.withDensity (fun x => ENNReal.ofReal (stair v x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← cell_integral hn v g]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hx : 0 ≤ stair v x := by unfold stair zeroOutside; split; exact hv _; exact le_rfl
  simp only [ENNReal.toReal_ofReal hx,smul_eq_mul]

theorem factor_sites (n : ℕ) (μ : Measure ℝ) (t : ℝ) (g : ℝ →ᵇ ℝ) :
    (∑ j : sites n, (∫ x in tile n j.val, g x) * (semigroup n t *ᵥ seed n μ) j) =
      factor n t μ g := by
  simp only [factor, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [semigroup, transition, transition, prob_symm (sites n) _ j i, avg, seed]
  ring

def anchor (i : sites n) := (i.val:ℝ)/n

theorem anchor_cell (hn : 0 < n) (i : sites n) : cell n (anchor i) = i.val :=
  (tile_iff hn _ _).mp ⟨le_rfl, div_lt_div_of_pos_right (by linarith) (by positivity)⟩

theorem row_test (hn : 0 < n) (t y : ℝ) (g : ℝ →ᵇ ℝ) :
    (∑ j : sites n, (∫ x in tile n j.val, g x) * density (box n) n t (anchor j) y) =
      test n t g y := by
  let v (j : sites n) := density (box n) n t (anchor j) y
  have he : stair v = fun x => density (box n) n t x y := by
    ext x
    by_cases h : cell n x ∈ sites n
    · let j : sites n := ⟨cell n x,h⟩
      rw [stair_inside (i := j) (x := x) rfl]
      simp only [v,density,anchor_cell hn]
      rfl
    · rw [stair_outside h,kernel_out _ (.inr h)]
  exact (cell_integral hn v g).symm.trans (by rw [he]; rfl)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

theorem grid_terminal {μ : Measure ℝ} [IsFiniteMeasure μ] {T ξ γ : ℝ}
    {X : ℝ≥0 → Ω → sites n → ℝ} {M : ℝ → Ω → sites n → ℝ} {W : WhiteNoise P F}
    (h : CellLaw W μ T ξ γ X M) (hn : 0 < n) (hT : 0 ≤ T)
    (hp : ∀ᵐ ω ∂P, ∀ j, 0 ≤ X T.toNNReal ω j) (g : ℝ →ᵇ ℝ) :
    Reads W (fun ω => observe g (cellMeasure hn (X T.toNNReal ω)) - factor n T μ g)
      (fun z => test n (T-z.1) g z.2.2 * before T z.1 (forcing ξ γ (cellField X) z)) := by
  have hr := reads_sum Finset.univ _ _ fun j : sites n =>
    reads_scale (∫ x in tile n j.val, g x)
      (grid_mild h hn (t := T) ⟨hT,le_rfl⟩ (anchor j))
  refine reads_congr hr ?_ (ae_of_all _ fun z => ?_)
  · filter_upwards [hp] with ω hw
    simp only [observe_cell hn _ hw, ← factor_sites, startValue, ← seed_integral hn μ,
      cellField, stair_inside (anchor_cell hn _), mul_sub, Finset.sum_sub_distrib]
  · simp only [← mul_assoc, ← Finset.sum_mul, row_test hn]

end Unified.Theory12
