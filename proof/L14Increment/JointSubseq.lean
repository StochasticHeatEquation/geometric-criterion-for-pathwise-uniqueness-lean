import L14Increment.ScaleBound
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}


def stageRecord (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (μ : FiniteMeasure ℝ) (D : ℕ → MarkedPRM (source i) P F) (n : ℕ) :=
  pairAt (D n) (row i n).layer μ (.power (α:=orderedAlpha i)) (by omega) (in_range i hg)

variable [F.IsComplete P] [F.IsRightContinuous]

theorem stage_record_tight (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (μ : FiniteMeasure ℝ) (D : ℕ → MarkedPRM (source i) P F) :
    TightRV (fun _ => P) (stageRecord i hg μ D) := by
  obtain ⟨C,hC,scale⟩ := row_scale_bound i
  exact joint_tight (Ωn:=fun _ => Ω) (Fn:=fun _ => F) (Pn:=fun _ => P)
    (j:=fun n => n+2) D (fun n => (row i n).layer) μ (.power (α:=orderedAlpha i))
    (fun n => by omega) (admissible i hg) (fun _ => by omega) hC scale

omit [F.IsRightContinuous] in
theorem stage_record_meas (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (μ : FiniteMeasure ℝ) (D : ℕ → MarkedPRM (source i) P F) (n : ℕ) :
    Measurable (stageRecord i hg μ D n) :=
  pair_meas (Ωn:=fun _ => Ω) (Fn:=fun _ => F) (Pn:=fun _ => P)
    (j:=fun n => n+2) D (fun n => (row i n).layer) μ (.power (α:=orderedAlpha i))
    (fun n => by omega) (admissible i hg) n

namespace Rows
variable (R : Rows i hg ν δ)

def upperDriver (n : ℕ) : MarkedPRM (source i) (law i) (past i) :=
  ((row i n).turn (n+2) (R n).val).driver (madeDriver (source i))

def record (n : ℕ) (ω : Base i) : Tight.State × Tight.State :=
  (stageRecord i hg (ν+δ) R.upperDriver n ω,
    stageRecord i hg ν (fun _ => madeDriver (source i)) n ω)

theorem record_tight : TightRV (fun _ => law i) R.record :=
  (stage_record_tight i hg (ν+δ) R.upperDriver).pair
    (stage_record_tight i hg ν (fun _ => madeDriver (source i)))

theorem record_meas (n : ℕ) : Measurable (R.record n) :=
  (stage_record_meas i hg (ν+δ) R.upperDriver n).prodMk
    (stage_record_meas i hg ν (fun _ => madeDriver (source i)) n)

theorem joint_subseq :
    ∃ (Q : ProbabilityMeasure (Tight.State × Tight.State)) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoInDistribution (fun n => R.record (φ n)) atTop id (fun _ => law i)
        (Q : Measure (Tight.State × Tight.State)) :=
  R.record_tight.subseq R.record_meas

end Rows

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.stage_record_tight
#print axioms SHEUnified.L14Increment.Rows.record_tight
#print axioms SHEUnified.L14Increment.Rows.record_meas
#print axioms SHEUnified.L14Increment.Rows.joint_subseq
