import SHEUnified.K2.MarkedClock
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


/-- No stage equation is an input here. The actual generated field satisfies
the K2 pairing since Limit.pre is the indicated finiteNoise definition. -/
theorem stage_driver_inputs [∀ n, (Fn n).IsComplete (Pn n)]
    (D : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
    (L : ∀ n, 2 ≤ n → Layer δ n) (μ : FiniteMeasure ℝ)
    (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n))
    (hu : ∀ n (hn : 2 ≤ n), u n = Driven.stage (D n hn) (L n hn)
      μ b (by omega : 0 < n) h.range) :
    (∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n)) ∧
    (∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω)) ∧
    ∀ n (hn : 2 ≤ n) (T : ℕ), FiniteOn (Pn n) (Driven.observed (D n hn) (L n hn))
      (Limit.select (L n hn) (intensity δ)) μ b (by omega : 0 < n) γ (u n) T := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    rw [hu n hn]
    exact stage_pred _ _ _ _ _ _
  · intro n hn
    rw [hu n hn]
    have hk : 0 < n := by omega
    exact generated_valid (D n hn) (L n hn) (recipe (L n hn) b hk h.range)
      μ (by positivity : 0 < 1/(n:ℝ))
  · intro n hn T
    rw [hu n hn]
    intro w
    exact stage_pair (D n hn) (L n hn) μ b (by omega : 0 < n) h.range w

theorem stage_truncated_driver [∀ n, (Fn n).IsComplete (Pn n)]
    (D : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
    (μ : FiniteMeasure ℝ) (b : Scheme δ.val) (h : Admissible δ.val γ)
    (u : ∀ n, Paths.Field (Ωn n))
    (hu : ∀ n (hn : 2 ≤ n), u n = Driven.stage (D n hn) (truncated δ (by omega : 0 < n))
      μ b (by omega : 0 < n) h.range) :
    (∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n)) ∧
    (∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω)) ∧
    DriverForm Pn Fn μ γ u δ.val b := by
  obtain ⟨hp,hv,hs⟩ := stage_driver_inputs D (fun n hn => truncated δ (by omega : 0 < n))
    μ b h u hu
  refine ⟨hp,hv,DriverForm.Truncated D ?_⟩
  intro n hn T _
  have he := hs n hn T
  rw [truncated_intensity] at he
  exact he

theorem stage_atomic_driver [∀ n, (Fn n).IsComplete (Pn n)]
    (D : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n))
    (hu : ∀ n (hn : 2 ≤ n), u n = Driven.stage (D n hn) (atomic δ (by omega : 0 < n))
      μ b (by omega : 0 < n) h.range) :
    (∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n)) ∧
    (∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω)) ∧
    DriverForm Pn Fn μ γ u 2 b := by
  obtain ⟨hp,hv,hs⟩ := stage_driver_inputs D (fun n hn => atomic δ (by omega : 0 < n))
    μ b h u hu
  refine ⟨hp,hv,DriverForm.Atomic D ?_⟩
  intro n hn T _
  have he := hs n hn T
  rw [atomic_intensity] at he
  exact he

end SHEUnified.K2

#check SHEUnified.K2.stage_driver_inputs
#print axioms SHEUnified.K2.stage_driver_inputs
#check SHEUnified.K2.stage_truncated_driver
#print axioms SHEUnified.K2.stage_truncated_driver
#check SHEUnified.K2.stage_atomic_driver
#print axioms SHEUnified.K2.stage_atomic_driver
