import Unified.L15Boundary.CriticalLocal
import StableCriticalLocalSurvival

/-! Both physical kernels at the branching endpoint. The original time
is included, and no assumption on a strict-parameter process is used. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17.Physical
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive.CriticalRange
variable {α γ b : ℝ} {K : Law}

theorem stable_reading_actual : StableReading :=
  fun j hg => stable_critical_scalar_split j hg criticalTime

theorem critical_one_step (ha : 1 < α ∧ α ≤ 2) (eq : α * γ = 1) :
    ∀ K, actualLaw.{0} K α γ → localSurvival K (powerIndex α γ) (1/1024) :=
  critical_local_of_stable stable_reading_actual ha eq

theorem critical_all_times (eq : α * γ = 1) (actual : actualLaw.{0} K α γ)
    (t : ℝ≥0) (ht : 0 < t) : ScalarSplit K t := by
  rcases actual with ⟨hg,rfl,rfl,_⟩ | ⟨a,hg,rfl,rfl,_⟩
  · have eg : γ = 1/2 := by linarith
    subst γ
    exact CriticalWhite.gaussian_critical_scalarSplit_all hg t ht
  · have eg : γ = 1 / a.val :=
      (eq_div_iff (zero_lt_one.trans a.property.1).ne').mpr ((mul_comm ..).trans eq)
    subst γ
    exact stable_critical_scalar_split a hg t

theorem critical_survival (ha : 1 < α ∧ α ≤ 2) (eq : α * γ = 1)
    (actual : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    localSurvival K (powerIndex α γ) b := by
  have h := critical_all_times eq actual (1-b).toNNReal
    (Real.toNNReal_pos.mpr (sub_pos.mpr hb.2))
  rcases actual with ⟨hg,rfl,rfl,_⟩ | ⟨j,hg,rfl,rfl,_⟩
  · exact local_of_scalar (i := none) ha hg hb h
  · exact local_of_scalar (i := some j) ha hg hb h

end SHEUnified.BoundaryFive.CriticalRange
