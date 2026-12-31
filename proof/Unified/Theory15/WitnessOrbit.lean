import Unified.Local17.WeakRealization
import Unified.Theory15.OrbitProjection

/- WeakRealization at b0dd9261d proves existence by actual extension.
The witnesses in Realization have right continuity before completeness.
ActualOrbit uses the reverse order. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem TopologicalSpace
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Theory15
open Shift Resolve Stable

universe u v
variable {Ω : Type u} {Δ : Type v} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    {γ : ℝ} {b : Index} {μ : State}
    {X : Paths.Process Ω} {Y : Paths.Process Δ} {z : Paths.Field Ω} {y : Paths.Field Δ}
    {τ : Ω → ℝ≥0} {σ : Δ → ℝ≥0}

open Local17.Physical (white_exists_all jump_exists_all)

theorem white_witness (hg : 1/2 ≤ γ ∧ γ < 1) : WhiteExists.{u} γ := by
  intro ν hν
  obtain ⟨S,l,R,p,H,r,c,W,Z,a,sol⟩ := white_exists_all.{u} hg ν hν
  exact ⟨S,l,R,p,H,c,r,W,Z,a,sol⟩

theorem white_cad_actual (hg : 1/2 ≤ γ ∧ γ < 1) :
    Nonempty (CadKernel (whiteKernel.{u} hg)) :=
  white_cad_kernel hg (white_witness hg)

theorem white_joint_actual (hg : 1/2 ≤ γ ∧ γ < 1) :
    Measurable (fun p : ℝ≥0 × State => whiteKernel.{u} hg p.1 p.2) :=
  white_borel hg (white_witness hg)

theorem jump_witness (hg : 1/b.val ≤ γ ∧ γ < 1) : JumpExists.{u} b γ := by
  intro ν hν
  obtain ⟨S,l,R,p,H,r,c,W,Z,a,sol⟩ := jump_exists_all.{u} (a:=b) hg ν hν
  exact ⟨S,l,R,p,H,c,r,W,Z,a,sol⟩

theorem jump_cad_actual (hg : 1/b.val ≤ γ ∧ γ < 1) :
    Nonempty (CadKernel (jumpKernel.{u} (b:=b) hg)) :=
  jump_cad_kernel hg (jump_witness hg)

theorem jump_joint_actual (hg : 1/b.val ≤ γ ∧ γ < 1) :
    Measurable (fun p : ℝ≥0 × State => jumpKernel.{u} (b:=b) hg p.1 p.2) :=
  jump_borel hg (jump_witness hg)

end Unified.Theory15
