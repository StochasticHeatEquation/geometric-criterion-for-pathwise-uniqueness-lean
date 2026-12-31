import Unified.DotTakeover.G04Laplace.G04FinalActualR6
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace G04.Dual.Grid
open Smooth

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : Set Ω} {A : Set E} {σ : E → WithTop ℝ≥0} {T : ℝ≥0}

/-- Product-space expectation, with exactly the two event indicators
and no enlargement of the original forward filtration. -/
theorem product_terminal_read (X₀ : Ω → FiniteMeasure ℝ) (V₀ : E → FiniteMeasure ℝ)
    (hX₀ : Measurable X₀) (hV₀ : Measurable V₀) (hB : MeasurableSet B) (hA : MeasurableSet A)
    {a : ℝ} (ha : 0 < a) :
    (∫ ζ in A, ∫ ω in B, Real.exp (-(∫ x, HeatStart.evolve (X₀ ω) a x ∂(V₀ ζ).toMeasure)) ∂P ∂Q) =
    ∫ z, (A ×ˢ B).indicator
      (fun z : E × Ω => Real.exp (-(∫ x, HeatStart.evolve (X₀ z.2) a x ∂(V₀ z.1).toMeasure))) z
      ∂Q.prod P := by
  let f (z : E × Ω) := Real.exp (-(∫ x, HeatStart.evolve (X₀ z.2) a x ∂(V₀ z.1).toMeasure))
  have he (z : E × Ω) : f z = (laplacePair a (X₀ z.2) (V₀ z.1)).toReal := by
    rw [laplacePair,ENNReal.toReal_ofReal (Real.exp_nonneg _),pair_symm ha,pair]
  have hm : Measurable f := by
    have hh := (laplace_read_joint_meas X₀ V₀ hX₀ hV₀ a).ennreal_toReal
    rw [funext he]
    exact hh
  have hbound (z : E × Ω) : ‖f z‖ ≤ 1 := by
    unfold f
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg (fun x => HeatStart.nonneg _ _ _)))
  have hi : Integrable f ((Q.restrict A).prod (P.restrict B)) :=
    Integrable.mono' (integrable_const (1:ℝ)) hm.aestronglyMeasurable (ae_of_all _ hbound)
  change (∫ ζ in A, ∫ ω in B, f (ζ,ω) ∂P ∂Q) =
    ∫ z, (A ×ˢ B).indicator f z ∂Q.prod P
  rw [integral_indicator (hA.prod hB),← Measure.prod_restrict]
  exact (integral_prod f hi).symm

/-- On the exact survivor event, the canonical held dual equals its
original actual recursion at the terminal state. -/
theorem held_terminal_read (X₀ : Ω → FiniteMeasure ℝ) (V : Paths.Process E) (a : ℝ)
    (hA : MeasurableSet (aliveEvent σ T)) :
    (∫ ζ in aliveEvent σ T, ∫ ω in B, Real.exp (-(∫ x, HeatStart.evolve (X₀ ω) a x ∂(V T ζ).toMeasure)) ∂P ∂Q) =
      ∫ ζ in aliveEvent σ T, ∫ ω in B,
        Real.exp (-(∫ x, HeatStart.evolve (X₀ ω) a x ∂(Lock.hold V σ T T ζ).toMeasure)) ∂P ∂Q := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hA] with ζ hz
  have hl : (T:WithTop ℝ≥0) < σ ζ := hz
  have h : T ≤ endTime T σ ζ := live_endTime le_rfl ζ hl.le
  rw [Lock.live (V:=V) h]

theorem compact_test_as_bcf (f : ℝ → ℝ) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hc : HasCompactSupport f) : ∃ g : ℝ →ᵇ ℝ, (g:ℝ → ℝ) = f :=
  ⟨ofCompactSupport f hs.continuous hc,rfl⟩

end G04.Dual.Grid
#print axioms G04.Dual.Grid.product_terminal_read
#print axioms G04.Dual.Grid.compact_test_as_bcf

#print axioms G04.Dual.Grid.held_terminal_read
