import Unified.L15Boundary.DimensionActual
import Unified.L15Boundary.Schedule

/-! The critical case for the threshold is an equality. These numerical
identities do not infer a uniqueness assertion from the absence of a grid. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v u
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law
variable {α γ ρ η : ℝ} {K : Law} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}
open Unified.Theory14
set_option maxHeartbeats 2500000

open SHEUnified.PairFive.Separate (Schedule exists_schedule_iff)

theorem geometric_gap (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    (3-α)/(α*(1-γ)) - 1 - dimensionOf ha hg =
      2 * (scaling α γ + rhoOf ha hg - 1) := by
  have hp := zero_lt_one.trans ha.1
  have hd : 0 < α-α*γ := sub_pos.mpr (mul_lt_of_lt_one_right hp hg.2)
  have h : (3-α)/(α*(1-γ)) = 2 * scaling α γ := by
    unfold scaling
    rw [show α*(1-γ) = α-α*γ by ring]
    field_simp
  rw [h,dimensionOf]
  ring

theorem threshold_iff (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    dimensionOf ha hg ≤ (3-α)/(α*(1-γ)) - 1 ↔ 1 ≤ scaling α γ + rhoOf ha hg := by
  have eq := geometric_gap ha hg
  constructor <;> intro h <;> linarith only [eq,h]

theorem threshold_equality (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    dimensionOf ha hg = (3-α)/(α*(1-γ)) - 1 ↔ scaling α γ + rhoOf ha hg = 1 := by
  have eq := geometric_gap ha hg
  constructor <;> intro h <;> linarith only [eq,h]

theorem separation_iff (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    (3-α)/(α*(1-γ)) - 1 < dimensionOf ha hg ↔ scaling α γ + rhoOf ha hg < 1 := by
  simpa only [not_le] using not_congr (threshold_iff ha hg)

theorem real_grid_iff (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    (∃ r β H q, Schedule (scaling α γ) (rhoOf ha hg) r β H q) ↔
      (3-α)/(α*(1-γ)) - 1 < dimensionOf ha hg :=
  (exists_schedule_iff ha hg).trans (separation_iff ha hg).symm

theorem threshold_at_any_return (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (h : SomeReturn.{v} α γ η) :
    (dimensionOf ha hg ≤ (3-α)/(α*(1-γ)) - 1 ↔ 1 ≤ scaling α γ + η) ∧
    (dimensionOf ha hg = (3-α)/(α*(1-γ)) - 1 ↔ scaling α γ + η = 1) ∧
    ((3-α)/(α*(1-γ)) - 1 < dimensionOf ha hg ↔ scaling α γ + η < 1) := by
  rw [(exact_return_iff ha hg).mp h]
  exact ⟨threshold_iff ha hg,threshold_equality ha hg,separation_iff ha hg⟩

end SHEUnified.BoundaryFive
