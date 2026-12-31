import Group07.K2Paper
import Group07.Primitive
import Group07.Native

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight RealInnerProductSpace

variable {a γ t : ℝ} {δ : Index} {C : ℝ≥0∞}
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
  {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
  {Fn : ∀ n, Filtration ℝ≥0 (mn n)}


open Unified.Group07

/-- The three paper estimates. Their complete signatures are also provided
separately in Original, ClockStrong and K2Paper. -/
def MarkedEstimates (Pn : ∀ n, Measure (Ωn n)) (t : ℝ) (b : Scheme a) (γ : ℝ)
    (u : ∀ n, Paths.Field (Ωn n)) : Prop :=
  uniform (fun n => ∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) < ∞ ∧
  (∀ n, 2 ≤ n → ∀ S : Set Plane, MeasurableSet S →
    (∫⁻ ω, normP ((box t).restrict S) a (coef b γ n (u n)) ω ∂Pn n) ≤
      (∫⁻ ω, mass ((box t).restrict S) (V (u n)) ω ∂Pn n) ^ ((2-a*γ)/a) *
      (∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) ^ (2*(a*γ-1)/a)) ∧
  (a * γ = 1 → ∀ n, 2 ≤ n → ∀ S : Set Plane, MeasurableSet S →
    (∫⁻ ω, normP ((box t).restrict S) a (coef b γ n (u n)) ω ∂Pn n) ≤
      (∫⁻ ω, mass ((box t).restrict S) (V (u n)) ω ∂Pn n) ^ (1/a)) ∧
  StripClock Pn t b γ u ∧ SeparateClock Pn t b γ u ∧
  (∀ e : HilbertBasis ℕ ℝ (Lp ℝ 2 (box t)),
    Tendsto (fun m => uniform (fun n => ∫⁻ ω, ‖stripVector t (u n) ω -
      (prefixSpace e m).starProjection (stripVector t (u n) ω)‖ₑ ∂Pn n)) atTop (𝓝 0)) ∧
  (t = 0 → ∀ A : ℕ → Lp ℝ 2 (box 0) →L[ℝ] Lp ℝ 2 (box 0),
    Tendsto (fun m => uniform (fun n => ∫⁻ ω, ‖stripVector 0 (u n) ω -
      A m (stripVector 0 (u n) ω)‖ₑ ∂Pn n)) atTop (𝓝 0))

variable [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]

theorem estimates_driver (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (driver : DriverForm Pn Fn μ γ u a b) : MarkedEstimates Pn t b γ u := by
  obtain ⟨hs,hi⟩ := marked_second_driver μ b h u ht hp hv driver
  obtain ⟨hc,hd⟩ := marked_clock_strong μ b h u ht hp hv driver
  refine ⟨hs,hi,fun hj => (marked_second_endpoint μ b h u ht hp hv driver hj).2,
    hc,hd,?_,fun _ => heat_projection_empty u⟩
  intro e
  simpa only [basisTail_apply] using heat_projection_tail μ b h u ht hp hv driver
    (fun n => stripVector t (u n)) (fun n hn => stripVector_ae (hv n hn) t) e

theorem estimates_original (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (driver : OriginalDriver Pn Fn μ γ u a b) : MarkedEstimates Pn t b γ u := by
  obtain ⟨hv,dr⟩ := original_inputs μ b h u hp driver
  exact estimates_driver μ b h u ht hp hv dr

theorem estimates_truncated (D : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
    (μ : FiniteMeasure ℝ) (b : Scheme δ.val) (h : Admissible δ.val γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hu : ∀ n (hn : 2 ≤ n), u n = Driven.stage (D n hn) (truncated δ (by omega : 0 < n))
      μ b (by omega : 0 < n) h.range) : MarkedEstimates Pn t b γ u := by
  obtain ⟨hp,hv,dr⟩ := stage_truncated_driver D μ b h u hu
  exact estimates_driver μ b h u ht hp hv dr

theorem estimates_atomic (D : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hu : ∀ n (hn : 2 ≤ n), u n = Driven.stage (D n hn) (atomic δ (by omega : 0 < n))
      μ b (by omega : 0 < n) h.range) : MarkedEstimates Pn t b γ u := by
  obtain ⟨hp,hv,dr⟩ := stage_atomic_driver D μ b h u hu
  exact estimates_driver μ b h u ht hp hv dr

theorem estimates_count (D : ∀ n, 2 ≤ n → PlaneNoise (Pn n) (Fn n) n)
    (M : ∀ n (hn : 2 ≤ n) (T : ℕ), 0 < T → ElementaryMap (D n hn) T)
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hs : ∀ n (hn : 2 ≤ n) (T : ℕ) (hT : 0 < T),
      (M n hn T hT).Solves b (by omega : 0 < n) h (hp n hn) μ) :
    MarkedEstimates Pn t b γ u := by
  obtain ⟨hv,dr,_⟩ := integral_stage_driver D M μ b h u hp hs
  exact estimates_driver μ b h u ht hp hv dr

theorem estimates_grid (D : ∀ n, 2 ≤ n → PlaneNoise (Pn n) (Fn n) n)
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hs : ∀ n (hn : 2 ≤ n) (T : ℕ), 0 < T →
      GridEquation (D n hn) μ b (by omega : 0 < n) γ (u n) T) :
    MarkedEstimates Pn t b γ u := by
  obtain ⟨hv,dr⟩ := scalar_direct_driver D μ b h u hp hs
  exact estimates_driver μ b h u ht hp hv dr

end SHEUnified.K2

#check SHEUnified.K2.estimates_driver
#print axioms SHEUnified.K2.estimates_driver
#check SHEUnified.K2.estimates_original
#print axioms SHEUnified.K2.estimates_original
#check SHEUnified.K2.estimates_truncated
#print axioms SHEUnified.K2.estimates_truncated
#check SHEUnified.K2.estimates_atomic
#print axioms SHEUnified.K2.estimates_atomic
#check SHEUnified.K2.estimates_count
#print axioms SHEUnified.K2.estimates_count
#check SHEUnified.K2.estimates_grid
#print axioms SHEUnified.K2.estimates_grid
