import DotBias6.WhiteLogCut
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q U b V c : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


def firstMoment : RealTest where
  f a x := exp (x-a/2) * (x-a)
  fa a x := exp (x-a/2) * (-(x-a)/2 - 1)
  fx a x := exp (x-a/2) * (x-a+1)
  fxx a x := exp (x-a/2) * (x-a+2)
  cont := by unfold Function.uncurry; fun_prop
  ca := by unfold Function.uncurry; fun_prop
  cx := by unfold Function.uncurry; fun_prop
  cxx := by unfold Function.uncurry; fun_prop
  da a x := by
    convert ((((hasDerivAt_id' a).div_const 2).const_sub x).exp).mul
      ((hasDerivAt_id' a).const_sub x) using 1
    ring
  dx a x := by
    convert (((hasDerivAt_id' x).sub_const (a/2)).exp).mul
      ((hasDerivAt_id' x).sub_const a) using 1
    ring
  dxx a x := by
    convert (((hasDerivAt_id' x).sub_const (a/2)).exp).mul
      (((hasDerivAt_id' x).sub_const a).add_const 1) using 1
    ring

def secondMoment : RealTest where
  f a x := exp (x-a/2) * ((x-a)^2-a)
  fa a x := exp (x-a/2) * (-((x-a)^2-a)/2 - 2*(x-a) - 1)
  fx a x := exp (x-a/2) * ((x-a)^2-a+2*(x-a))
  fxx a x := exp (x-a/2) * ((x-a)^2-a+4*(x-a)+2)
  cont := by unfold Function.uncurry; fun_prop
  ca := by unfold Function.uncurry; fun_prop
  cx := by unfold Function.uncurry; fun_prop
  cxx := by unfold Function.uncurry; fun_prop
  da a x := by
    convert ((((hasDerivAt_id' a).div_const 2).const_sub x).exp).mul
      ((((hasDerivAt_id' a).const_sub x).pow 2).sub (hasDerivAt_id' a)) using 1
    simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
    ring
  dx a x := by
    convert (((hasDerivAt_id' x).sub_const (a/2)).exp).mul
      ((((hasDerivAt_id' x).sub_const a).pow 2).sub_const a) using 1
    simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
    ring
  dxx a x := by
    have h := (hasDerivAt_id' x).sub_const a
    convert (((hasDerivAt_id' x).sub_const (a/2)).exp).mul
      (((h.pow 2).sub_const a).add (h.const_mul 2)) using 1
    simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
    ring

variable [IsProbabilityMeasure P] [F.IsComplete P]
theorem apply_heat_test (h : Bounded X q F P C) (f : RealTest)
    (hf : ∀ a x, f.drift a x = 0) :
    Martingale (fun t ω => f.f (q t ω) (X t ω)) F P := by
  have he : f.correct X q = fun t ω => f.f (q t ω) (X t ω) := by
    funext t ω
    simp only [RealTest.correct,hf,integral_zero,sub_zero]
  rw [← he]
  exact Grid.formula h f

theorem three_tests (h : Bounded X q F P C) :
    let Y := fun t ω => X t ω - q t ω
    let Z := fun t ω => exp (X t ω - q t ω / 2)
    Martingale (fun t ω => Z t ω * Y t ω) F P ∧
    Martingale (fun t ω => Z t ω * ((Y t ω)^2 - q t ω)) F P ∧
    Martingale (fun t ω => mode (1/2) (q t ω) (X t ω)) F P := by
  intro Y Z
  refine ⟨apply_heat_test h firstMoment ?_,apply_heat_test h secondMoment ?_,
    apply_heat_test h (modeTest (1/2)) (mode_cancel _)⟩
  · intro a x
    simp only [RealTest.drift,firstMoment]
    ring
  · intro a x
    simp only [RealTest.drift,secondMoment]
    ring
#print axioms three_tests
end DotBias6
