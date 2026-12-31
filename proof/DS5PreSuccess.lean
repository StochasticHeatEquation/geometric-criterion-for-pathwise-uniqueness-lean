import DS5DriverBudget

/-! Obtain event measurability before any lower estimate. Consequently the
   driver test quantified over proofs of measurability is nonvacuous. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Stable SheTheorem
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Cut
set_option maxHeartbeats 2200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h : ℝ}
    {p : Trial P F q H a K A h}

open DS5.Success Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.Group19.Killed (Right)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
variable [F.IsComplete P] [F.IsRightContinuous] {b R : ℝ} {X : Paths.Process Ω}
  {θ : Ω → Ω} {δ : Ω → State} {J : ℕ} {μ : State}
  {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E} {N : Ω → E}

theorem pre_success (exit : ExitData p X θ id δ b)
    (ord : OrderedRestart P F p.t p.cut μ X θ id N ρ f)
    (rc : Right P p.t 2 p.mass) (hj : h = s J) (R : ℝ) :
    MeasurableSet (p.success (R⁻¹/2) R) := by
  letI := complete p
  have ms := tube_meas (mart p) (super p) (upper_rc exit ord) (right p rc)
    ((floor_cont J H R).div_const 2) R
  have h2 : filtration p (2-p.t) = F 2 := congrArg F (term p)
  rw [h2] at ms
  have mS : MeasurableSet[F 2] (elapsed p X θ id (R⁻¹/2) R (2-p.t)) :=
    Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) ms (same (R:=R) exit hj)
  have mr : MeasurableSet[F 2] (p.survives (R⁻¹/2) R) :=
    Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) mS (exit.same_event (R⁻¹/2) R)
  exact (F.le p.t _ p.mc).inter (F.le 2 _ mr)

#print axioms pre_success
end DS5.Cut
