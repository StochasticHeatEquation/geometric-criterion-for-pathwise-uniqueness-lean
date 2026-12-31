import Group07.Shots
import Group07.RawCount
import Group07.Marked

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

/-- The two observed-noise alternatives use the scalar equation against
the actual measure and its stated compensator. The direct count alternative
uses a single count driver per level with elementary compensated integrals. -/
inductive OriginalDriver (Pn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (Pn n)]
    (Fn : ∀ n, Filtration ℝ≥0 (mn n)) (μ : FiniteMeasure ℝ) (γ : ℝ)
    (u : ∀ n, Paths.Field (Ωn n)) : ∀ a, Scheme a → Prop where
  | Truncated {δ : Index} {b : Scheme δ.val}
      (D : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
      (hs : ∀ n (hn : 2 ≤ n),
        StageMild (Pn n) μ n (Driven.observed (D n hn) (truncated δ (by omega : 0 < n)))
          ((intensity δ).restrict (univ ×ˢ univ ×ˢ Icc (1/(n:ℝ)) (n:ℝ)))
          b γ (u n)) :
      OriginalDriver Pn Fn μ γ u δ.val b
  | Atomic {δ : Index} {b : Scheme 2}
      (D : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
      (hs : ∀ n (hn : 2 ≤ n),
        StageMild (Pn n) μ n (Driven.observed (D n hn) (atomic δ (by omega : 0 < n)))
          (((volume : Measure ℝ).comap NNReal.toReal).prod
            (volume.prod (ENNReal.ofReal (2*(n:ℝ)^2) • Measure.dirac (1/(n:ℝ)))))
          b γ (u n)) :
      OriginalDriver Pn Fn μ γ u 2 b
  | Direct {b : Scheme 2} (N : ∀ n, 2 ≤ n → Set Plane → Ωn n → ℕ)
      (hs : ∀ n (hn : 2 ≤ n) (m : ℕ), 0 < m →
        CountShots (Pn n) (N n hn) μ b (by omega : 0 < n) γ (u n) m) :
      OriginalDriver Pn Fn μ γ u 2 b


theorem original_inputs (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n))
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (driver : OriginalDriver Pn Fn μ γ u a b) :
    (∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω)) ∧ DriverForm Pn Fn μ γ u a b := by
  cases driver with
  | @Truncated δ b' D hs =>
    have he (n : ℕ) (hn : 2 ≤ n) :
        StageMild (Pn n) μ n (Driven.observed (D n hn) (truncated δ (by omega : 0 < n)))
          (Limit.select (truncated δ (by omega : 0 < n)) (intensity δ)) b' γ (u n) := by
      rw [truncated_intensity]
      exact hs n hn
    refine ⟨fun n hn => valid_of_shots (D n hn) _ μ b' (by omega : 0 < n) h (hp n hn)
      (he n hn),DriverForm.Truncated D ?_⟩
    intro n hn T _
    rw [← truncated_intensity δ (by omega : 0 < n)]
    exact finite_of_shots (D n hn) _ μ b' (by omega : 0 < n) h (hp n hn) (he n hn)
  | @Atomic δ b' D hs =>
    have he (n : ℕ) (hn : 2 ≤ n) :
        StageMild (Pn n) μ n (Driven.observed (D n hn) (atomic δ (by omega : 0 < n)))
          (Limit.select (atomic δ (by omega : 0 < n)) (intensity δ)) b' γ (u n) := by
      rw [atomic_intensity]
      exact hs n hn
    refine ⟨fun n hn => valid_of_shots (D n hn) _ μ b' (by omega : 0 < n) h (hp n hn)
      (he n hn),DriverForm.Atomic D ?_⟩
    intro n hn T _
    rw [← atomic_intensity δ (by omega : 0 < n)]
    exact finite_of_shots (D n hn) _ μ b' (by omega : 0 < n) h (hp n hn) (he n hn)
  | @Direct b' N hs =>
    have H (n : ℕ) (hn : 2 ≤ n) := count_shots_inputs (hp n hn) hn (hs n hn)
    exact ⟨fun n hn => (H n hn).1,DriverForm.Direct N (fun n hn => (H n hn).2)⟩

/-- The supplied fields need not be the generated ones, but the latter
are actual instances of both observed-noise alternatives. -/
theorem original_truncated_stage (D : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
    (μ : FiniteMeasure ℝ) (b : Scheme δ.val) (h : Admissible δ.val γ)
    [∀ n, (Fn n).IsComplete (Pn n)] :
    let u : ∀ n, Paths.Field (Ωn n) := fun n =>
      if hn : 2 ≤ n then Driven.stage (D n hn) (truncated δ (by omega : 0 < n))
        μ b (by omega : 0 < n) h.range else fun _ _ _ => 0
    (∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n)) ∧
      OriginalDriver Pn Fn μ γ u δ.val b := by
  intro u
  refine ⟨?_,OriginalDriver.Truncated D ?_⟩
  · intro n hn
    dsimp only [u]
    rw [dif_pos hn]
    exact stage_pred _ _ _ _ _ _
  · intro n hn
    dsimp only [u]
    rw [dif_pos hn,← truncated_intensity δ (by omega : 0 < n)]
    exact stage_mild _ _ _ _ _ _

theorem original_atomic_stage (D : ∀ n, 2 ≤ n → MarkedPRM δ (Pn n) (Fn n))
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (h : Admissible 2 γ)
    [∀ n, (Fn n).IsComplete (Pn n)] :
    let u : ∀ n, Paths.Field (Ωn n) := fun n =>
      if hn : 2 ≤ n then Driven.stage (D n hn) (atomic δ (by omega : 0 < n))
        μ b (by omega : 0 < n) h.range else fun _ _ _ => 0
    (∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n)) ∧
      OriginalDriver Pn Fn μ γ u 2 b := by
  intro u
  refine ⟨?_,OriginalDriver.Atomic D ?_⟩
  · intro n hn
    dsimp only [u]
    rw [dif_pos hn]
    exact stage_pred _ _ _ _ _ _
  · intro n hn
    dsimp only [u]
    rw [dif_pos hn,← atomic_intensity δ (by omega : 0 < n)]
    exact stage_mild _ _ _ _ _ _

theorem marked_second_original [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (driver : OriginalDriver Pn Fn μ γ u a b) :
    uniform (fun n => ∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) < ∞ ∧
    ∀ n, 2 ≤ n → ∀ S : Set Plane, MeasurableSet S →
      (∫⁻ ω, normP ((box t).restrict S) a (coef b γ n (u n)) ω ∂Pn n) ≤
        (∫⁻ ω, mass ((box t).restrict S) (V (u n)) ω ∂Pn n) ^ ((2-a*γ)/a) *
        (∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) ^ (2*(a*γ-1)/a) := by
  obtain ⟨hv,dr⟩ := original_inputs μ b h u hp driver
  exact marked_second_driver μ b h u ht hp hv dr

theorem marked_endpoint_original [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    (μ : FiniteMeasure ℝ) (b : Scheme a) (h : Admissible a γ)
    (u : ∀ n, Paths.Field (Ωn n)) (ht : 0 ≤ t)
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (driver : OriginalDriver Pn Fn μ γ u a b) (hj : a * γ = 1) :
    uniform (fun n => ∫⁻ ω, normP (box t) 2 (V (u n)) ω ∂Pn n) < ∞ ∧
    ∀ n, 2 ≤ n → ∀ S : Set Plane, MeasurableSet S →
      (∫⁻ ω, normP ((box t).restrict S) a (coef b γ n (u n)) ω ∂Pn n) ≤
        (∫⁻ ω, mass ((box t).restrict S) (V (u n)) ω ∂Pn n) ^ (1/a) := by
  obtain ⟨hv,dr⟩ := original_inputs μ b h u hp driver
  exact marked_second_endpoint μ b h u ht hp hv dr hj


end SHEUnified.K2

#check SHEUnified.K2.original_inputs
#print axioms SHEUnified.K2.original_inputs
#check SHEUnified.K2.original_truncated_stage
#print axioms SHEUnified.K2.original_truncated_stage
#check SHEUnified.K2.original_atomic_stage
#print axioms SHEUnified.K2.original_atomic_stage
#check SHEUnified.K2.marked_second_original
#print axioms SHEUnified.K2.marked_second_original
#check SHEUnified.K2.marked_endpoint_original
#print axioms SHEUnified.K2.marked_endpoint_original
