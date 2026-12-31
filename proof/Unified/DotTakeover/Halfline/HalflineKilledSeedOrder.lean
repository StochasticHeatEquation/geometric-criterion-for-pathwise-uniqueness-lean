import Unified.DotTakeover.Halfline.HalflineKilledPast
open Filter Set MeasureTheory Unified Unified.Absorption SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline
open Group15V2.Halfline Stable Driven
variable {H : Set ℝ} {d : ℝ} (p : Scheme) (μ : FiniteMeasure ℝ)
def pulseCoeff (H : Set ℝ) (d : ℝ) (C : ℝ) (q : Plane) (z : Point) :=
  Real.exp (-C*(q.1-z.1))*killed H d (q.1-z.1) q.2 z.2.1
theorem pulseCoeff_nonneg (side : H = Ioi d ∨ H = Iio d) (q : Plane) (z : Point) :
    0 ≤ pulseCoeff H d p.C q z := by
  unfold pulseCoeff
  apply mul_nonneg (Real.exp_pos _).le
  by_cases ht : 0 < q.1-(z.1:ℝ)
  · exact (killed_bounds side ht _ _).1
  · have h : ¬ (z.1:ℝ) < q.1 := mt sub_pos.mpr ht
    simp [killed,heatKernel,h]
theorem strength_nonneg (u : Driven.Profile) (a : Point) : 0 ≤ strength p u a :=
  mul_nonneg ((Joint.evolution p).bounds _ _).1 (le_max_right _ _)
theorem strength_mono {u v : Driven.Profile} (a : Point) (h : u a.1 a.2.1 ≤ v a.1 a.2.1) :
    strength p u a ≤ strength p v a := by
  unfold strength
  exact mul_le_mul_of_nonneg_right ((Joint.evolution p).increasing _ h) (le_max_right _ _)

theorem sparse_integrable {M : Tape} (hs : Sparse M) (f : Point → ℝ) :
    Integrable f (M : Measure Point) := by
  obtain ⟨s,hs⟩ := hs
  rw [← Measure.restrict_eq_self_of_ae_mem hs]
  exact IntegrableOn.finset

theorem marked_seed_nonneg (side : H = Ioi d ∨ H = Iio d)
    (hb : ∀ᵐ y ∂μ.toMeasure, y ∈ H) (M : Tape) (u : Driven.Profile) (q : Plane) :
    0 ≤ markedSeed H d p μ M u q := by
  refine add_nonneg ((initial (β:=μ) (σ:=μ) p side hb le_rfl q).1) (integral_nonneg fun a => ?_)
  exact mul_nonneg (pulseCoeff_nonneg p side q a) ((indicator_nonneg fun _ _ => strength_nonneg p u a) a.1)

theorem marked_seed_mono (side : H = Ioi d ∨ H = Iio d)
    {M : Tape} (hs : Sparse M) {u v : Driven.Profile} (q : Plane)
    (h : ∀ r, 0 < r → ∀ x, u r x ≤ v r x) :
    markedSeed H d p μ M u q ≤ markedSeed H d p μ M v q := by
  unfold markedSeed
  apply add_le_add_right
  refine integral_mono (sparse_integrable hs _) (sparse_integrable hs _) fun a => ?_
  apply mul_le_mul_of_nonneg_left _ (pulseCoeff_nonneg p side q a)
  by_cases ha : 0 < a.1
  · rw [indicator_of_mem ha,indicator_of_mem ha]
    exact strength_mono p a (h _ (NNReal.coe_pos.mpr ha) _)
  · simp [ha]

#print axioms sparse_integrable
#print axioms marked_seed_nonneg
#print axioms marked_seed_mono
end SHEClosed.Actual.Takeover.Halfline
