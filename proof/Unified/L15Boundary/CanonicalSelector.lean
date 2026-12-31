import Unified.L15Boundary.LabelBuilder
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open scoped NNReal ENNReal ProbabilityTheory
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels)
open Unified.Local16 Unified.Local16.Strong
open DS5.Grid Group06.Disjoint
namespace SHEUnified.PairFive.Separate.Canonical
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {k β L b c C h : ℝ}
  {N : ℕ} {hh : 0 < h}

theorem mesh_time (i : labels h) : (meshT i : ℝ) = i.val.1 :=
  Real.coe_toNNReal _ (by linarith [i.property.1.1])

/-- Supply only time, centre and the original weight to the L09 selector.
All unused paths in this record are identically zero. Its empty cut does not define
the selected event, nor is this record used as either post-selection trial. -/
def selector (wt : Weights P F X k β L b c C h N hh)
    (i : labels h) (q H K A : ℝ) (hA : 0 < A) : Trial P F q H (k+1/2) K A h where
  t := meshT i
  x := i.val.2
  tx := by rw [mesh_time]; exact ⟨i.property.1.1,i.property.1.2,abs_le.mpr i.property.2.1⟩
  J := fun r => {y | |y-i.val.2| < K * ((r:ℝ) - meshT i + h)^(1/q)}
  step := by
    intro r hr
    have le : (meshT i : ℝ) ≤ r := hr.1
    exact ⟨(r:ℝ) - meshT i + h, by linarith, by linarith, rfl⟩
  w := wt.w i
  wm := wt.past i
  wb := ae_of_all _ (wt.bounds i)
  cut := ∅
  mc := (F _).measurableSet_empty
  M := fun _ _ => 0
  mart := martingale_const _ _ _
  mn := fun _ _ => ae_of_all _ (fun _ => le_rfl)
  exitBound := ae_of_all _ (fun _ => mul_nonneg hA.le (Real.rpow_nonneg hh.le _))
  mass := fun _ _ => 0
  dom := fun _ _ => ae_of_all _ (fun _ => le_rfl)
  X := fun _ _ _ => 0
  xm := fun _ _ _ _ => measurable_const
  xn := fun _ _ => ae_of_all _ (fun _ _ _ => le_rfl)
  loc := by
    intro v hv
    refine ⟨fun _ _ => ⊤,monotone_const,?_,fun _ _ => le_top,
      ae_of_all _ (fun _ => Eventually.of_forall (fun _ => le_top)),?_⟩
    · intro n t
      simp
    · exact fun _ => martingale_const _ _ _
  endpoint := fun _ _ => EventuallyEq.rfl
  bound := fun _ _ _ _ => ae_of_all _ (fun _ => le_rfl)

theorem selector_screen (wt : Weights P F X k β L b c C h N hh)
    (i : labels h) (q H K A : ℝ) (hA : 0 < A) :
    DS5.Gate09.Screen (selector wt i q H K A hA) X k L b C N :=
  wt.to_screen i (mesh_time i) rfl EventuallyEq.rfl

end SHEUnified.PairFive.Separate.Canonical

