import Unified.L15Boundary.CriticalWhiteActual

/-! The branch condition here is αγ=1. The uniqueness threshold k+ρ=1 is separate.
The Gaussian factorization is already proved. The stable input needs only
one prescribed time, with no hypothesis in the strict regime. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17.Physical
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive.CriticalRange
universe v


def criticalTime : ℝ≥0 := (1-(1/1024:ℝ)).toNNReal

theorem criticalTime_eq : (criticalTime : ℝ) = 1023/1024 := by
  rw [criticalTime,Real.coe_toNNReal (1-1/1024) (by norm_num)]
  norm_num

def StableReading : Prop :=
  ∀ j : Stable.Index,
    ∀ hg : 1 / orderedAlpha (some j) ≤ 1/j.val ∧ 1/j.val < 1,
      ScalarSplit (orderedKernel.{0} (some j) hg) criticalTime

theorem critical_split_at (stable : StableReading)
    {α γ : ℝ} (eq : α * γ = 1)
    (i : Option Stable.Index) (hi : orderedAlpha i = α)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) :
    ScalarSplit (orderedKernel.{0} i hg) criticalTime := by
  subst α
  cases i with
  | none =>
    change 2 * γ = 1 at eq
    have fixed : γ = 1/2 := by linarith
    subst γ
    exact CriticalWhite.gaussian_critical_scalarSplit hg
  | some j =>
    change j.val * γ = 1 at eq
    have fixed : γ = 1 / j.val :=
      (eq_div_iff (zero_lt_one.trans j.property.1).ne').mpr ((mul_comm ..).trans eq)
    subst γ
    exact stable j hg

theorem critical_local_of_stable (stable : StableReading) {α γ : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (eq : α * γ = 1) :
    ∀ K, actualLaw.{0} K α γ → localSurvival K (powerIndex α γ) (1/1024) := by
  intro K actual
  rcases actual with ⟨hg,rfl,rfl,_⟩ | ⟨j,hg,rfl,rfl,_⟩
  · exact local_of_scalar (i := none) ha hg (by constructor <;> norm_num)
      (critical_split_at stable eq none rfl hg)
  · exact local_of_scalar (i := some j) ha hg (by constructor <;> norm_num)
      (critical_split_at stable eq (some j) rfl hg)

end SHEUnified.BoundaryFive.CriticalRange
