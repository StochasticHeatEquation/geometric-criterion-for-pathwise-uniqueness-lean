import Unified.DotTakeover.SampleUpperCenterEvent
import Unified.DotTakeover.OccupationRestart
import Mathlib.MeasureTheory.Function.Floor
import CellKernel20
set_option maxHeartbeats 400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation (FM)
open G23.JointLaw (path path_meas path_agrees)
open Strong (Cad)
open SHEUnified.G20Cells (cutApprox cutApprox_tendsto atGrid bin)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
local instance : TopologicalSpace.PseudoMetrizableSpace FM := SHEUnified.R2B.read_inducing.pseudoMetrizableSpace

theorem cad_eval_joint : Measurable (fun z : ℝ≥0×Cad => z.2.val z.1) := by
  let τ : ℝ≥0×Cad → WithTop ℝ≥0 := fun z => z.1
  let f : ℝ≥0 → (ℝ≥0×Cad) → FM := fun t z => z.2.val t
  let F : ℝ≥0 → MeasurableSpace (ℝ≥0×Cad) := fun _ => inferInstance
  have hF : Monotone F := fun _ _ _ => le_rfl
  have hle : ∀ t, F t ≤ (inferInstance : MeasurableSpace (ℝ≥0×Cad)) := fun _ => le_rfl
  have ht (t : ℝ≥0) : MeasurableSet[F t] {z | τ z ≤ ↑t} := by
    change MeasurableSet {z : ℝ≥0×Cad | (z.1:WithTop ℝ≥0) ≤ ↑t}
    simp only [WithTop.coe_le_coe]
    exact measurableSet_le measurable_fst measurable_const
  have hf (t : ℝ≥0) : Measurable (f t) :=
    (measurable_pi_apply t).comp (measurable_subtypeVal.comp measurable_snd)
  have hstep (n : ℕ) : Measurable (fun z => f (cutApprox τ n z) z) :=
    SHEUnified.G20Cells.grid_meas hF hle ht hf n
  apply measurable_of_tendsto_metrizable' atTop hstep
  apply tendsto_pi_nhds.mpr
  intro z
  have ht' := cutApprox_tendsto τ z
  have hc := (isRightContinuous_iff_continuousWithinAt_Ici.mp z.2.property.isRightContinuous) z.1
  change Tendsto (fun n => cutApprox τ n z) atTop (𝓝[≥] z.1) at ht'
  exact hc.tendsto.comp ht'

theorem actual_joint_version {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {a : ℝ} {μ ν : FM} {X Y : Paths.Process Ω} {ux uy : Paths.Field Ω}
    (dx : Paths.WeakData P F a μ X ux) (dy : Paths.WeakData P F a ν Y uy)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure) :
    ∃ X' Y' Z' : Paths.Process Ω,
      Measurable (Function.uncurry X') ∧ Measurable (Function.uncurry Y') ∧
      Measurable (Function.uncurry Z') ∧
      (∀ᵐ w ∂P, ∀ t, X' t w = X t w ∧ Y' t w=Y t w ∧ Z' t w=gapState X Y t w) := by
  let x' := fun t w => (path μ X w).val t
  let y' := fun t w => (path ν Y w).val t
  have mx : Measurable (Function.uncurry x') := cad_eval_joint.comp
    (measurable_fst.prodMk ((path_meas dx).comp measurable_snd))
  have my : Measurable (Function.uncurry y') := cad_eval_joint.comp
    (measurable_fst.prodMk ((path_meas dy).comp measurable_snd))
  have ht : ∀ᵐ w ∂P, ∀ t, (y' t w).toMeasure ≤ (x' t w).toMeasure := by
    filter_upwards [path_agrees dx,path_agrees dy,ho] with w hw hv h t
    change ((path ν Y w).val t).toMeasure ≤ ((path μ X w).val t).toMeasure
    rw [hw t,hv t]
    exact h t
  let A := {w | ∀ t, (y' t w).toMeasure ≤ (x' t w).toMeasure}
  have hA : MeasurableSet A := by
    apply MeasurableSet.of_compl
    exact F.le 0 _ (Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P) (ae_iff.mp ht) 0)
  let X' := fun t => A.indicator (x' t)
  let Y' := fun t => A.indicator (y' t)
  let Z' := gapState X' Y'
  have mx' : Measurable (Function.uncurry X') := mx.indicator (measurable_snd hA)
  have my' : Measurable (Function.uncurry Y') := my.indicator (measurable_snd hA)
  have ho' (p : ℝ≥0×Ω) : (Y' p.1 p.2).toMeasure ≤ (X' p.1 p.2).toMeasure := by
    by_cases h : p.2∈A
    · dsimp [X',Y']
      rw [indicator_of_mem h,indicator_of_mem h]
      exact h p.1
    · simp [X',Y',indicator_of_notMem h]
  have mz' : Measurable (Function.uncurry Z') := by
    apply Measurable.subtype_mk
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have mxx : Measurable (fun z : ℝ≥0×Ω => (X' z.1 z.2).toMeasure B) :=
      (Measure.measurable_coe hB).comp (measurable_subtypeVal.comp mx')
    have myy : Measurable (fun z : ℝ≥0×Ω => (Y' z.1 z.2).toMeasure B) :=
      (Measure.measurable_coe hB).comp (measurable_subtypeVal.comp my')
    have he : (fun z : ℝ≥0×Ω => (Z' z.1 z.2).toMeasure B) =
        (fun z : ℝ≥0×Ω => (X' z.1 z.2).toMeasure B-(Y' z.1 z.2).toMeasure B) := by
      funext z
      exact Measure.sub_apply hB (ho' z)
    exact he ▸ mxx.sub myy
  refine ⟨X',Y',Z',mx',my',mz',?_⟩
  filter_upwards [path_agrees dx,path_agrees dy,ht] with w hw hv h t
  have hmem : w∈A := h
  have hX : X' t w = X t w := (indicator_of_mem hmem (x' t)).trans (hw t)
  have hY : Y' t w = Y t w := (indicator_of_mem hmem (y' t)).trans (hv t)
  refine ⟨hX,hY,?_⟩
  apply FiniteMeasure.toMeasure_injective
  change (X' t w).toMeasure-(Y' t w).toMeasure = (X t w).toMeasure-(Y t w).toMeasure
  rw [hX,hY]

end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.cad_eval_joint
#print axioms Unified.DotTakeover.SampleUpper.actual_joint_version

