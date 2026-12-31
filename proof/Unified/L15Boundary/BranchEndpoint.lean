import Unified.L15Boundary.ScalarSplit
import Unified.L15Boundary.OneStep

/-! Endpoint specialization at the single original physical time.
The scalar factorization is explicitly assumed only in the critical case. -/

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17.Physical
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ

variable {i : Option Stable.Index} {α γ b t L : ℝ}
    {K : Unified.Local17.Physical.Law} {ν δ : FM}

def branchTime : ℝ≥0 := ((1:ℝ) - 1/1024).toNNReal

def EndpointSplit (α γ : ℝ) : Prop :=
  α * γ = 1 → ∀ i : Option Stable.Index, orderedAlpha i = α →
    ∀ hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1,
      ScalarSplit (orderedKernel.{0} i hg) branchTime

theorem step_of_scalar (ha : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (h : ScalarSplit (orderedKernel.{0} i hg) branchTime) :
    OneStep (orderedAlpha i) γ :=
  ⟨orderedKernel.{0} i hg,ordered_actual.{0} hg,
    local_of_scalar ha hg (b := 1/1024) (by constructor <;> norm_num) h⟩

theorem EndpointSplit.step (h : EndpointSplit α γ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) (he : α*γ = 1) :
    OneStep α γ := by
  by_cases e : α = 2
  · subst α
    exact step_of_scalar (i := none) ha hg (h he none rfl hg)
  · let j : Stable.Index := ⟨α,ha.1,lt_of_le_of_ne ha.2 e⟩
    exact step_of_scalar (i := some j) ha hg (h he (some j) rfl hg)

theorem EndpointSplit.boundaries (h : EndpointSplit α γ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) (he : α*γ = 1) :
    WitnessedBoundary.{v} α γ :=
  boundaries_of_one_step ha hg (h.step ha hg he)

end SHEUnified.BoundaryFive
