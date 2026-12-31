import Unified.Local17.ZoomJumpHeat
import Unified.Local17.WeakHeat

/-! Interfaces with the canonical integral version, the absorbing zero
state, and the deterministic-start kernel, in the original universe. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom.Jump
open Unified.Stable Filter Topology

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


open Physical (FM focus powerIndex)
open SHEClosed.Actual.Regularity
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {γ : ℝ} {ν : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem local_of_weak (sol : Stable.WeakSolution D γ ν X u) :
    LocalWeakSolution D γ ν X u := by
  refine ⟨sol.admissible,sol.paths,?_⟩
  intro f hf
  obtain ⟨hm,I,hI,he⟩ := sol.equation f hf
  have hp := markField_predictable sol.paths.predictable γ hf.1.continuous.measurable
  obtain ⟨_,hb⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hc := localCost_of_clock sol.paths.predictable
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans sol.admissible.1)
    hf.1.continuous.measurable hb sol.global_clock
  exact ⟨hm,I,IsIntegral.compensated hI hp hc,he⟩

theorem weak (hT : 0 < T) (x : ℝ) (sol : Stable.WeakSolution D γ ν X u) :
    let k := powerIndex a.val γ
    Stable.WeakSolution (scaledPRM D hT x) γ (focus T k x ν)
      (process T k x X) (field T k x u) :=
  (local_weak hT x (local_of_weak sol)).toSolution

theorem start_of_local (sol : LocalWeakSolution D γ ν X u) :
    Shift.JumpStart D γ (fun _ => ν) X u := by
  have p := sol.paths
  refine ⟨⟨sol.admissible,⟨p.adapted,p.initial,p.cadlag,p.gaussian,p.predictable,p.leftDensity⟩,
    ?_⟩,(stable_paths sol).fixed⟩
  intro f hf
  obtain ⟨hi,I,hI,he⟩ := sol.equation f hf
  exact ⟨I,hI,he.mono fun _ hw => ⟨hi,hw⟩⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem local_of_start (s : Shift.JumpStart D γ (fun _ => ν) X u) :
    LocalWeakSolution D γ ν X u := by
  refine ⟨s.1.admissible,(s.1.paths.deterministic s.2).weakData,?_⟩
  intro f hf
  obtain ⟨I,hI,he⟩ := s.1.equation f hf
  exact ⟨he.exists.choose_spec.1,I,hI,he.mono fun _ hw => hw.2⟩

theorem start (hT : 0 < T) (x : ℝ) (s : Shift.JumpStart D γ (fun _ => ν) X u) :
    let k := powerIndex a.val γ
    Shift.JumpStart (scaledPRM D hT x) γ (fun _ => focus T k x ν)
      (process T k x X) (field T k x u) :=
  start_of_local (local_weak hT x (local_of_start s))

theorem law (hT : 0 < T) (x : ℝ) (s : Shift.JumpStart D γ (fun _ => ν) X u)
    (t : ℝ≥0) :
    let k := powerIndex a.val γ
    P.map (process T k x X t) = Shift.jumpKernel.{v} (b:=a) s.1.admissible t (focus T k x ν) :=
  Shift.jump_from_state (start hT x s) t

theorem realized (hT : 0 < T) (x : ℝ) (sol : LocalSolution D γ ν X u) :
    let k := powerIndex a.val γ
    Physical.realizedHeat (Shift.jumpKernel.{v} (b:=a) sol.admissible) a.val (focus T k x ν)
      P (changed F hT) (process T k x X) (field T k x u) :=
  Physical.jump_weak_heat (Rescale.focusNonzero (NNReal.coe_pos.mpr hT) _ _ sol.nonzero)
    (local_weak hT x sol.weakSolution)

end Unified.Local17.Zoom.Jump

#check Unified.Local17.Zoom.Jump.local_of_weak
#print axioms Unified.Local17.Zoom.Jump.local_of_weak
#check Unified.Local17.Zoom.Jump.weak
#print axioms Unified.Local17.Zoom.Jump.weak
#check Unified.Local17.Zoom.Jump.start_of_local
#print axioms Unified.Local17.Zoom.Jump.start_of_local
#check Unified.Local17.Zoom.Jump.local_of_start
#print axioms Unified.Local17.Zoom.Jump.local_of_start
#check Unified.Local17.Zoom.Jump.start
#print axioms Unified.Local17.Zoom.Jump.start
#check Unified.Local17.Zoom.Jump.law
#print axioms Unified.Local17.Zoom.Jump.law
#check Unified.Local17.Zoom.Jump.realized
#print axioms Unified.Local17.Zoom.Jump.realized
