import Unified.Theory05.WalshJoint

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

open Unified

/-- Real C¹,² tests for a path-dependent energy clock. -/
structure RealTest where
  f : ℝ → ℝ → ℝ
  fa : ℝ → ℝ → ℝ
  fx : ℝ → ℝ → ℝ
  fxx : ℝ → ℝ → ℝ
  cont : Continuous (Function.uncurry f)
  ca : Continuous (Function.uncurry fa)
  cx : Continuous (Function.uncurry fx)
  cxx : Continuous (Function.uncurry fxx)
  da : ∀ a x, HasDerivAt (fun b => f b x) (fa a x) a
  dx : ∀ a x, HasDerivAt (f a) (fx a x) x
  dxx : ∀ a x, HasDerivAt (fx a) (fxx a x) x

def mode (r a x : ℝ) := Real.exp (r*x - r^2*a/2)

def modeTest (r : ℝ) : RealTest where
  f := mode r
  fa a x := mode r a x * (0 - r^2/2)
  fx a x := mode r a x * r
  fxx a x := mode r a x * r * r
  cont := by unfold Function.uncurry mode; fun_prop
  ca := by unfold Function.uncurry mode; fun_prop
  cx := by unfold Function.uncurry mode; fun_prop
  cxx := by unfold Function.uncurry mode; fun_prop
  da a x := by
    have h := (((hasDerivAt_id' a).const_mul (r^2)).div_const 2).const_sub (r*x)
    simpa [mode] using! h.exp
  dx a x := by
    have h := ((hasDerivAt_id' x).const_mul r).sub_const (r^2*a/2)
    simpa [mode] using! h.exp
  dxx a x := by
    have h := ((hasDerivAt_id' x).const_mul r).sub_const (r^2*a/2)
    simpa [mode] using! h.exp.mul_const r

def RealTest.drift (f : RealTest) (a x : ℝ) := f.fa a x + f.fxx a x / 2

theorem mode_cancel (r a x : ℝ) : (modeTest r).drift a x = 0 := by
  simp only [RealTest.drift,modeTest]
  ring

/-- The zero measure only supplies a value on exceptional paths. -/
def clockMeasure (q : ℝ≥0 → ℝ) : Measure ℝ := by
  classical
  exact if h : Monotone q ∧ Continuous q then (integrator q h.1 h.2).measure else 0

def RealTest.correct (f : RealTest) (X q : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  f.f (q t ω) (X t ω) - ∫ s in Ioc (0:ℝ) t,
    f.drift (q s.toNNReal ω) (X s.toNNReal ω) ∂clockMeasure (fun r => q r ω)

omit m in
theorem real_cancel (r : ℝ) (X q : ℝ≥0 → Ω → ℝ) :
    (modeTest r).correct X q = fun t ω => mode r (q t ω) (X t ω) := by
  funext t ω
  simp only [RealTest.correct,mode_cancel,integral_zero,sub_zero]
  rfl

/-- Remaining real Itô input for an arbitrary continuous local martingale.
The same stops must work for a finite family of tests, on a fixed horizon. -/
def RealIto (F : Filtration ℝ≥0 m) (P : Measure Ω) : Prop :=
  ∀ (X q : ℝ≥0 → Ω → ℝ), X 0 = 0 → q 0 = 0 → Adapted F X → Adapted F q →
    (∀ᵐ ω ∂P, Continuous (fun t => X t ω)) →
    (∀ᵐ ω ∂P, Monotone (fun t => q t ω) ∧ Continuous (fun t => q t ω)) →
    Locally (fun Z => Martingale Z F P) F X P →
    Locally (fun Z => Martingale Z F P) F (fun t ω => X t ω ^ 2 - q t ω) P →
    ∀ (T : ℝ≥0) (k : ℕ) (f : Fin k → RealTest),
      ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F τ P ∧
        ∀ n i, Martingale (stoppedProcess (cap ((f i).correct X q) T) (τ n)) F P

#print axioms real_cancel
end Theory05.Walsh
