import TriHeatReadCopy

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

variable {Δ : Type*} [n : MeasurableSpace Δ] [StandardBorelSpace Δ]
    {R : Twice P → Δ} {κ : Kernel Ω (Space × Δ)} [IsMarkovKernel κ]

/-- The conditional distribution is taken from the joint limit itself.
The second physical record has the original noise law on almost every
fibre of the lower sample, simultaneously on all its coordinates. -/
structure DriverKernel (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (a γ : ℝ) (u : Paths.Field Ω) (Q : Measure (Twice P × Space))
    [IsProbabilityMeasure Q] (S : Ω → Δ) (R : Twice P → Δ)
    (L : Sample Q → Δ) (κ : Kernel Ω (Space × Δ)) : Prop where
  kernel : CausalLimit P F a γ u Q R κ
  record : MeasurePreserving (fun z => (lowerSide P Q z,(addedPath Q z,L z)))
    (prob Q) (P ⊗ₘ κ)
  law : ∀ᵐ x ∂P, (κ x).map Prod.snd = P.map S

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem CausalLimit.driver {S : Ω → Δ} {L : Sample Q₀ → Δ}
    (l : CausalLimit P F a γ u Q₀ R κ) (j : Joint (twice P) f₀ V₀ A B Q₀ φ)
    (ms : Measurable S) (mr : Measurable R) (ml : Measurable L)
    (hr : R =ᵐ[twice P] S ∘ Triangle.second P)
    (hl : L =ᵐ[prob Q₀] R ∘ old Q₀) :
    DriverKernel P F a γ u Q₀ S R L κ := by
  refine ⟨l,⟨((first_law P).measurable.comp (meas_old Q₀)).prodMk
    ((meas_path Q₀).prodMk ml),?_⟩,l.fibre_driver j mr ms hr⟩
  refine (Measure.map_congr ?_).trans (kernel_law j mr l.joint).map_eq
  filter_upwards [hl] with z hz
  exact Prod.ext rfl (Prod.ext rfl hz)


end SHEUnified.TriHeat
end
