import SHEUnified.K2.MarkedClock

/-! Separate the direct-count second-norm argument from the mass estimate.
The supplied finite second moments and mean are needed only for the clock. -/
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace

variable {a γ t : ℝ} {δ : Index} {C : ℝ≥0∞}
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
  {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
  {Fn : ∀ n, Filtration ℝ≥0 (mn n)}

theorem marked_second_direct [∀ n, (Fn n).IsComplete (Pn n)]
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (h : Admissible 2 γ) (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (counts : ∀ n, 2 ≤ n → Set Plane → Ωn n → ℕ)
    (hs : ∀ n (hn : 2 ≤ n) (m : ℕ), 0 < m →
      CountEquation (Pn n) (counts n hn) μ b (by omega : 0 < n) γ (u n) m) :
    uniform (fun n => ∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) < ∞ ∧
    ∀ n, 2 ≤ n → ∀ S : Set Plane, MeasurableSet S →
      (∫⁻ ω, normP ((box t).restrict S) 2 (coef b γ n (u n)) ω ∂Pn n) ≤
        (∫⁻ ω, mass ((box t).restrict S) (V (u n)) ω ∂Pn n) ^ ((2-2*γ)/2) *
        (∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) ^ (2*(2*γ-1)/2) := by
  constructor
  · obtain ⟨N,hN⟩ := exists_nat_gt t
    have hpos : 0 < N := by exact_mod_cast ht.trans_lt hN
    refine lt_of_le_of_lt ?_ (nativeBound_fin μ h N).lt_top
    refine iSup_le fun n => iSup_le fun hn => ?_
    exact (lintegral_mono (norm_restrict hN.le (V (u n)))).trans
      (direct_uniform (N:=counts n hn) μ b (by omega : 0 < n) h hpos hn (hp n hn) (hv n hn) (hs n hn N hpos))
  · intro n hn S _
    let : SFinite (box t) := by unfold box; infer_instance
    exact expectation_interp (P:=Pn n) (box t) S b h n (hp n hn)

theorem marked_second_driver [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (driver : DriverForm Pn Fn μ γ u a b) :
    uniform (fun n => ∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) < ∞ ∧
    ∀ n, 2 ≤ n → ∀ S : Set Plane, MeasurableSet S →
      (∫⁻ ω, normP ((box t).restrict S) a (coef b γ n (u n)) ω ∂Pn n) ≤
        (∫⁻ ω, mass ((box t).restrict S) (V (u n)) ω ∂Pn n) ^ ((2-a*γ)/a) *
        (∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) ^ (2*(a*γ-1)/a) := by
  cases driver with
  | Truncated D hs => exact marked_truncated D μ _ h u ht hp hv hs
  | Atomic D hs => exact marked_atomic D μ _ h u ht hp hv hs
  | Direct N hs => exact marked_second_direct μ _ h u ht hp hv N hs

/-- When a*gamma=1 the zero power is omitted, including at the zero horizon. -/
theorem marked_second_endpoint [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hv : ∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω))
    (driver : DriverForm Pn Fn μ γ u a b) (hj : a * γ = 1) :
    uniform (fun n => ∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) < ∞ ∧
    ∀ n, 2 ≤ n → ∀ S : Set Plane, MeasurableSet S →
      (∫⁻ ω, normP ((box t).restrict S) a (coef b γ n (u n)) ω ∂Pn n) ≤
        (∫⁻ ω, mass ((box t).restrict S) (V (u n)) ω ∂Pn n) ^ (1/a) := by
  refine ⟨(marked_second_driver μ b h u ht hp hv driver).1, ?_⟩
  intro n hn S _
  exact endpoint t S b h hj n (hp n hn)

end SHEUnified.K2

#check SHEUnified.K2.marked_second_direct
#print axioms SHEUnified.K2.marked_second_direct
#check SHEUnified.K2.marked_second_driver
#print axioms SHEUnified.K2.marked_second_driver
#check SHEUnified.K2.marked_second_endpoint
#print axioms SHEUnified.K2.marked_second_endpoint
#check SHEUnified.K2.marked_clock
#print axioms SHEUnified.K2.marked_clock
