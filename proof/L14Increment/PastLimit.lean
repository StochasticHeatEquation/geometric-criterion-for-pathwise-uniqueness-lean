import L14Increment.TwoPast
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


theorem record_future (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (μ : FiniteMeasure ℝ) (D : ℕ → MarkedPRM (source i) P F) (n : ℕ) (t : ℝ≥0) :
    Measurable[aug P (futureCounts (D n).count t)]
      (afterCut t ∘ stageRecord i hg μ D n) := by
  apply @Measurable.of_eval Ω Obs (fun _ => ℝ) (aug P (futureCounts (D n).count t)) _
  rintro ⟨j,c⟩
  by_cases hz : 2 ≤ c.1 ∧ t ≤ Limit.start j c
  · simp only [Function.comp,afterCut,stageRecord,pairAt,laterRaw,ite_eq_left hz]
    exact future_cell (D n) (row i n).layer j hz.1 hz.2
  simp only [Function.comp,afterCut,stageRecord,pairAt,laterRaw,ite_eq_right hz]
  exact measurable_const

namespace Rows
variable (R : Rows i hg ν δ)

theorem recorded (n : ℕ) (t : ℝ≥0) :
    Measurable[past i t] (Records.together t ∘ R.record n) :=
  (Tight.past_meas (R.upperDriver n) (row i n).layer (ν+δ) (.power (α:=orderedAlpha i))
    (by omega) (admissible i hg) t).prodMk
      (Tight.past_meas (madeDriver (source i)) (row i n).layer ν (.power (α:=orderedAlpha i))
        (by omega) (admissible i hg) t)

theorem independent (n : ℕ) (t : ℝ≥0) :
    IndepFun (Records.together t ∘ R.record n) (afterCut t ∘ Prod.fst ∘ R.record n) (law i) ∧
    IndepFun (Records.together t ∘ R.record n) (afterCut t ∘ Prod.snd ∘ R.record n) (law i) := by
  have past_le := (R.recorded n t).comap_le.trans (le_aug (law i) (past i t))
  exact ⟨indep_of_indep_of_le (aug_indep ((R.upperDriver n).future t)) past_le
      (record_future i hg (ν+δ) R.upperDriver n t).comap_le,
    indep_of_indep_of_le (aug_indep ((madeDriver (source i)).future t)) past_le
      (record_future i hg ν (fun _ => madeDriver (source i)) n t).comap_le⟩

theorem both [P.IsComplete] {Z : Ω → Records} (hz : Measurable Z)
    {φ : ℕ → ℕ} (h : TendstoInDistribution (fun n => R.record (φ n)) atTop
      Z (fun _ => law i) P) :
    RawRealization P (usual P (Records.history hz)) (Prod.fst ∘ Z) ∧
    RawRealization P (usual P (Records.history hz)) (Prod.snd ∘ Z) := by
  constructor
  · refine Records.realize hz hz.fst (fun _ => le_sup_left) (fun t => ?_)
    have e := pass_factor (Records.continuous t) ((after_cont t).comp continuous_fst) h
      (fun n => (R.independent (φ n) t).1)
    exact indep_of_indep_of_le e (Records.info_le Z t) le_rfl
  · refine Records.realize hz hz.snd (fun _ => le_sup_right) (fun t => ?_)
    have e := pass_factor (Records.continuous t) ((after_cont t).comp continuous_snd) h
      (fun n => (R.independent (φ n) t).2)
    exact indep_of_indep_of_le e (Records.info_le Z t) le_rfl
end Rows

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.record_future
#print axioms SHEUnified.L14Increment.Rows.recorded
#print axioms SHEUnified.L14Increment.Rows.independent
#print axioms SHEUnified.L14Increment.Rows.both
