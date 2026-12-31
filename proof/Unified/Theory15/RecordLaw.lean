import Unified.Theory15.Absorption
import Unified.CoupleMap
import Unified.ResolveIteration
import Mathlib.MeasureTheory.Constructions.Cylinders

open MeasureTheory ProbabilityTheory Set Filter SheTheorem TopologicalSpace
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Theory15
open Shift Resolve Stable

universe v
variable {Ω Δ : Type v} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
  {X : Paths.Process Ω} {Y : Paths.Process Δ} {τ : Ω → ℝ≥0} {σ : Δ → ℝ≥0}
  {K : ℝ≥0 → Kernel State State} [∀ t, IsMarkovKernel (K t)]
  {stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))}
  {later : IsStoppingTime G (fun w => (σ w : WithTop ℝ≥0))}
  {A : Set Ω} {B : Set Δ}

def ScheduleLaw (P : Measure Ω) (X : Paths.Process Ω) (K : ℝ≥0 → Kernel State State)
    (stop : IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0))) : Prop :=
  ∀ ⦃n : ℕ⦄ (d : Fin n → ℝ≥0), StoppedSample P X K stop d

variable {I : Type*}

def futureRecord (X : Paths.Process Ω) (τ : Ω → ℝ≥0) (r : I → ℝ≥0) (w : Ω) :=
  fun i => X (τ w + r i) w

def panelKernel (K : ℝ≥0 → Kernel State State) (r : I → ℝ≥0) (J : Finset I) :
    Kernel State (J → State) :=
  let e := Fintype.equivFin J
  (calendarKernel K (fun i => r (e.symm i).val)).map (fun z j => z (e j))

omit [IsProbabilityMeasure P] [∀ t, IsMarkovKernel (K t)] in
theorem ScheduleLaw.meas (h : ScheduleLaw P X K stop) (r : I → ℝ≥0) :
    Measurable (futureRecord X τ r) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply (0 : Fin 1)).comp
    (h (orderedGaps (fun _ : Fin 1 => r i))).time_read

omit [IsProbabilityMeasure P] [∀ t, IsMarkovKernel (K t)] in
theorem ScheduleLaw.panel (h : ScheduleLaw P X K stop) (ha : MeasurableSet[stop.measurableSpace] A)
    (r : I → ℝ≥0) (J : Finset I) :
    ((P.restrict A).map (futureRecord X τ r)).map (J.restrict (π:=fun _ => State)) =
      panelKernel K r J ∘ₘ (P.restrict A).map (Shift.state τ X) := by
  let e := Fintype.equivFin J
  let d := fun i => r (e.symm i).val
  let f := fun (z : Fin (Fintype.card J) → State) (j : J) => z (e j)
  have mf : Measurable f := Measurable.of_eval fun j => measurable_pi_apply (e j)
  have h1 := h (orderedGaps d)
  have e1 : (J.restrict (π:=fun _ => State)) ∘ futureRecord X τ r =
      f ∘ (fun w i => X (τ w + d i) w) := by
    funext w j
    simp [Finset.restrict_def,f,d,futureRecord]
  rw [Measure.map_map (Finset.measurable_restrict J) (h.meas r),e1,
    ← Measure.map_map mf h1.time_read,h1.calendar ha,Measure.map_comp _ _ mf]
  rfl

omit [IsProbabilityMeasure P] [∀ t, IsMarkovKernel (K t)] in
/-- Equal unnormalised start laws on two past events suffice.
The source spaces and the two filtrations may differ. -/
theorem ScheduleLaw.common (h : ScheduleLaw P X K stop) (g : ScheduleLaw Q Y K later)
    (ha : MeasurableSet[stop.measurableSpace] A) (hb : MeasurableSet[later.measurableSpace] B)
    (hi : (P.restrict A).map (Shift.state τ X) = (Q.restrict B).map (Shift.state σ Y))
    (r : I → ℝ≥0) :
    (P.restrict A).map (futureRecord X τ r) = (Q.restrict B).map (futureRecord Y σ r) := by
  let : ∀ J : Finset I, IsFiniteMeasure (panelKernel K r J ∘ₘ
      (Q.restrict B).map (Shift.state σ Y)) := fun J => by
    rw [← g.panel hb r J]
    infer_instance
  refine IsProjectiveLimit.unique (α:=fun _ : I => State)
    (P:=fun J => panelKernel K r J ∘ₘ (Q.restrict B).map (Shift.state σ Y)) ?_ ?_
  · intro J
    exact (h.panel ha r J).trans (congrArg (fun ν => panelKernel K r J ∘ₘ ν) hi)
  · exact fun J => g.panel hb r J

end Unified.Theory15
