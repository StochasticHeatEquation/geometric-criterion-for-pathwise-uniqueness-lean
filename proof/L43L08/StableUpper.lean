import L43L08.SpatialProjection
import L43L08.UpperMark
import R4Stable
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}

open DotCM.Order43
set_option maxHeartbeats 3200000

theorem stable_order43 (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) :
    let Z := fullArray N .all
    let D := Gate.oneWay L T ∘ Z
    let z := fun e => r (μ,e)
    let A := {ω | 0 < w (Z ω)}
    (∀ n : ℕ, UpperMark N b γ μ s hh x hc (leftDensity (Strong.track (z ∘ D))) n) →
      ∀ᵐ ω ∂P, ω ∈ A → Order s (z ∘ Z) (z ∘ D) ω := by
  intro Z D z A up
  have sol := Strong.realize_marked N μ (b:=b) ha hr
  have hd : Adapted F (Strong.track (z ∘ D)) := by
    intro t
    exact ((Gate.state_known N (b:=b) ha hr μ t).comp (Gate.upward_known N p t)).comp
      (Gate.mark_known N t)
  have hg := (div_pos zero_lt_one (zero_lt_one.trans ha.lower)).trans_le ha.power
  apply order_of_strips43 s p.original.measurable (gate_qmp N p)
    (z:=z) (hr.measurable.comp measurable_prodMk_left) sol.data.leftDensity
  exact mark_strips (b:=b) s hh x hc sol hg.le ha.sub.le
    (SHEUnified.Group22.PathReader.predictable hd) up

end DotCM.Fields
