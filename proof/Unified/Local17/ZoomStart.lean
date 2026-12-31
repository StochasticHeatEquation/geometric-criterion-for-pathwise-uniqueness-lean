import Unified.Local17.ZoomWalsh
import Unified.Local17.WeakHeat

/-! Deterministic initial measures, including the absorbing origin, on
the actual transformed space. There is no upper bound on observation time. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


open Physical (FM focus powerIndex)
open SHEClosed.Actual.Regularity
variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {ν : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem white_weak (hT : 0 < T) (x : ℝ) (sol : Gaussian.WeakSolution W γ ν X u) :
    let k := powerIndex 2 γ
    Gaussian.WeakSolution (noise W hT x) γ (focus T k x ν) (process T k x X) (field T k x u) :=
  white_weak_of_walsh hT x sol (test_walsh W hT x sol.admissible.2 u)

theorem start_of_weak (sol : Gaussian.WeakSolution W γ ν X u) :
    Shift.WhiteStart W γ (fun _ => ν) X u := by
  have p := sol.paths
  refine ⟨⟨sol.admissible,⟨p.adapted,p.initial,p.cadlag,p.gaussian,p.predictable,p.leftDensity⟩,
    ?_⟩,(gaussian_paths sol).fixed⟩
  intro f hf
  obtain ⟨hi,hl,he⟩ := sol.equation f hf
  exact ⟨hl,he.mono fun _ hw => ⟨hi,hw⟩⟩

theorem weak_of_start (s : Shift.WhiteStart W γ (fun _ => ν) X u) :
    Gaussian.WeakSolution W γ ν X u := by
  refine ⟨s.1.admissible,(s.1.paths.deterministic s.2).weakData,?_⟩
  intro f hf
  obtain ⟨hl,he⟩ := s.1.equation f hf
  exact ⟨he.exists.choose_spec.1,hl,he.mono fun _ hw => hw.2⟩

theorem white_start (hT : 0 < T) (x : ℝ) (s : Shift.WhiteStart W γ (fun _ => ν) X u) :
    let k := powerIndex 2 γ
    Shift.WhiteStart (noise W hT x) γ (fun _ => focus T k x ν)
      (process T k x X) (field T k x u) :=
  start_of_weak (white_weak hT x (weak_of_start s))

theorem white_law (hT : 0 < T) (x : ℝ) (s : Shift.WhiteStart W γ (fun _ => ν) X u)
    (t : ℝ≥0) :
    let k := powerIndex 2 γ
    P.map (process T k x X t) = Shift.whiteKernel.{v} s.1.admissible t (focus T k x ν) :=
  Shift.white_from_state (white_start hT x s) t

theorem white_realized (hT : 0 < T) (x : ℝ) (sol : Gaussian.Solution W γ ν X u) :
    let k := powerIndex 2 γ
    Physical.realizedHeat (Shift.whiteKernel.{v} sol.admissible) 2 (focus T k x ν)
      P (changed F hT) (process T k x X) (field T k x u) :=
  Physical.white_weak_heat (Rescale.focusNonzero (NNReal.coe_pos.mpr hT) _ _ sol.nonzero)
    (white_weak hT x sol.weakSolution)

end Unified.Local17.Zoom

#check Unified.Local17.Zoom.white_weak
#print axioms Unified.Local17.Zoom.white_weak
#check Unified.Local17.Zoom.start_of_weak
#print axioms Unified.Local17.Zoom.start_of_weak
#check Unified.Local17.Zoom.weak_of_start
#print axioms Unified.Local17.Zoom.weak_of_start
#check Unified.Local17.Zoom.white_start
#print axioms Unified.Local17.Zoom.white_start
#check Unified.Local17.Zoom.white_law
#print axioms Unified.Local17.Zoom.white_law
#check Unified.Local17.Zoom.white_realized
#print axioms Unified.Local17.Zoom.white_realized
