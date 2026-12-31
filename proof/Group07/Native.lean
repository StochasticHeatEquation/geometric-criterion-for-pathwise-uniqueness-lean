import Group07.Scalar
import Group07.Original
import Group07.StageDriver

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


theorem original_direct_prm
    (D : ∀ n, 2 ≤ n → PlaneNoise (Pn n) (Fn n) n)
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (u : ∀ n, Paths.Field (Ωn n))
    (hs : ∀ n (hn : 2 ≤ n) (T : ℕ), 0 < T →
      NativeMild (D n hn) μ b (by omega : 0 < n) γ (u n) T) :
    OriginalDriver Pn Fn μ γ u 2 b :=
  OriginalDriver.Direct (fun n hn => (D n hn).count)
    (fun n hn T hT => native_count_shots (hs n hn T hT))

/-- The actual count driver in the K2 interface. Path validity is proved
before the existing count_of_closure is invoked on the encoded field. -/
theorem stage_direct_driver
    (D : ∀ n, 2 ≤ n → PlaneNoise (Pn n) (Fn n) n)
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (u : ∀ n, Paths.Field (Ωn n))
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hs : ∀ n (hn : 2 ≤ n) (T : ℕ), 0 < T →
      NativeMild (D n hn) μ b (by omega : 0 < n) γ (u n) T) :
    (∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω)) ∧
    DriverForm Pn Fn μ γ u 2 b := by
  have hv (n : ℕ) (hn : 2 ≤ n) := (count_shots_inputs (hp n hn) hn
    (fun T hT => native_count_shots (hs n hn T hT))).1
  exact ⟨hv,DriverForm.Direct (fun n hn => (D n hn).count)
    (fun n hn T hT => native_count_equation (hp n hn) (hv n hn) (hs n hn T hT))⟩


/-- The three inputs are predictability, the actual count measure,
and the scalar mild equation via elementary sums. -/
theorem original_scalar_prm
    (D : ∀ n, 2 ≤ n → PlaneNoise (Pn n) (Fn n) n)
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n))
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hs : ∀ n (hn : 2 ≤ n) (T : ℕ), 0 < T →
      GridEquation (D n hn) μ b (by omega : 0 < n) γ (u n) T) :
    OriginalDriver Pn Fn μ γ u 2 b :=
  original_direct_prm D μ b u (fun n hn T hT => native_of_grid h (hp n hn) (hs n hn T hT))

theorem scalar_direct_driver
    (D : ∀ n, 2 ≤ n → PlaneNoise (Pn n) (Fn n) n)
    (μ : FiniteMeasure ℝ) (b : Scheme 2) (h : Admissible 2 γ)
    (u : ∀ n, Paths.Field (Ωn n))
    (hp : ∀ n, 2 ≤ n → Paths.PredictableField (Fn n).predictable (u n))
    (hs : ∀ n (hn : 2 ≤ n) (T : ℕ), 0 < T →
      GridEquation (D n hn) μ b (by omega : 0 < n) γ (u n) T) :
    (∀ n, 2 ≤ n → ∀ᵐ ω ∂Pn n, Valid (slices (u n) ω)) ∧
    DriverForm Pn Fn μ γ u 2 b :=
  stage_direct_driver D μ b u hp
    (fun n hn T hT => native_of_grid h (hp n hn) (hs n hn T hT))

end SHEUnified.K2

#check SHEUnified.K2.original_direct_prm
#print axioms SHEUnified.K2.original_direct_prm
#check SHEUnified.K2.stage_direct_driver
#print axioms SHEUnified.K2.stage_direct_driver
#check SHEUnified.K2.original_scalar_prm
#print axioms SHEUnified.K2.original_scalar_prm
#check SHEUnified.K2.scalar_direct_driver
#print axioms SHEUnified.K2.scalar_direct_driver
