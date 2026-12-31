import Unified.ConvMild

/-! Pathwise translation of the noise clock and the spacetime square norm.
The original event already controls every horizon, so the time shift may be
chosen separately on every path. -/
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Clock

private def slab (r T : ℝ≥0) : Measure (ℝ × ℝ) :=
  volume.restrict (Prod.fst ⁻¹' Ioc (r:ℝ) (↑(r+T):ℝ))

private theorem slab_le (r T : ℝ≥0) : slab r T ≤ spaceTime (r+T) := by
  rw [Conv.spaceTime_eq]
  exact Measure.restrict_mono (preimage_mono (Ioc_subset_Ioc_left r.coe_nonneg)) le_rfl

private theorem slide (r T : ℝ≥0) :
    MeasurePreserving (fun p : ℝ × ℝ => ((r:ℝ),0) + p) (spaceTime T) (slab r T) := by
  let b := fun p : ℝ × ℝ => ((r:ℝ),0) + p
  have hb : MeasurePreserving b volume volume := measurePreserving_add_left _ _
  have he : b ⁻¹' (Prod.fst ⁻¹' Ioc (r:ℝ) (↑(r+T):ℝ)) =
      Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ) := by ext p; simp [b]
  rw [Conv.spaceTime_eq, ← he]
  exact hb.restrict_preimage (measurableSet_Ioc.preimage measurable_fst)

variable {Ω : Type*} {u : Paths.Field Ω} {j : ℝ}

theorem power_shift (τ : Ω → ℝ≥0) (u : Paths.Field Ω) (j : ℝ) (ω : Ω) (T : ℝ≥0) :
    (∫⁻ p, power (fun s z => u (τ z+s) z) j ω p ∂spaceTime T) =
      ∫⁻ p in Prod.fst ⁻¹' Ioc (τ ω:ℝ) (↑(τ ω+T):ℝ), power u j ω p := by
  have he : MeasurableEmbedding (fun p : ℝ × ℝ => ((τ ω:ℝ),0) + p) :=
    (Homeomorph.addLeft ((τ ω:ℝ),(0:ℝ))).measurableEmbedding
  change _ = ∫⁻ p, power u j ω p ∂slab (τ ω) T
  rw [← (slide (τ ω) T).map_eq, he.lintegral_map, Conv.spaceTime_eq]
  apply setLIntegral_congr_fun (measurableSet_Ioc.preimage measurable_fst)
  intro p hp
  simp [power,Real.toNNReal_add (τ ω).coe_nonneg hp.1.le]

theorem clock_shift (τ : Ω → ℝ≥0) (ω : Ω)
    (h : ∀ T, (∫⁻ p, power u j ω p ∂spaceTime T) < ∞) (T : ℝ≥0) :
    (∫⁻ p, power (fun s z => u (τ z+s) z) j ω p ∂spaceTime T) < ∞ := by
  rw [power_shift]
  exact lt_of_le_of_lt (lintegral_mono' (slab_le (τ ω) T) le_rfl) (h _)

theorem l2_shift (τ : Ω → ℝ≥0) (ω : Ω)
    (h : ∀ T, MemLp (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ)) 2 (spaceTime T))
    (T : ℝ≥0) :
    MemLp (fun p : ℝ × ℝ => (u (τ ω+p.1.toNNReal) ω p.2 : ℝ)) 2 (spaceTime T) := by
  refine (((h _).mono_measure (slab_le (τ ω) T)).comp_measurePreserving (slide (τ ω) T)).ae_eq ?_
  rw [Conv.spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  simp [Real.toNNReal_add (τ ω).coe_nonneg hp.1.le]

variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : SheTheorem.WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem gaussian_energy (h : Gaussian.Solution W γ μ X u) (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      (∫⁻ p, power (fun s z => u (τ z+s) z) (2*γ) ω p ∂spaceTime T) < ∞ ∧
      MemLp (fun p : ℝ × ℝ => (u (τ ω+p.1.toNNReal) ω p.2 : ℝ)) 2 (spaceTime T) := by
  filter_upwards [h.global_clock, Conv.gaussian_l2 h] with ω hc hl T
  exact ⟨clock_shift τ ω hc T, l2_shift τ ω hl T⟩

theorem stable_energy (h : Stable.LocalSolution D γ μ X u) (τ : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      (∫⁻ p, power (fun s z => u (τ z+s) z) (α.val*γ) ω p ∂spaceTime T) < ∞ ∧
      MemLp (fun p : ℝ × ℝ => (u (τ ω+p.1.toNNReal) ω p.2 : ℝ)) 2 (spaceTime T) := by
  filter_upwards [h.global_clock, Conv.stable_l2 h] with ω hc hl T
  exact ⟨clock_shift τ ω hc T, l2_shift τ ω hl T⟩

end Unified.Shift
#print axioms Unified.Shift.power_shift
#print axioms Unified.Shift.clock_shift
#print axioms Unified.Shift.l2_shift
#print axioms Unified.Shift.gaussian_energy
#print axioms Unified.Shift.stable_energy
