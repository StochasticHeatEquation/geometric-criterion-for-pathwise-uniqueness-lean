import Unified.Theory05.WalshCoordinates
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

/-- A test in the increasing bracket coordinate a and the state x. -/
structure Test where
  f : ℝ → ℝ → ℂ
  fa : ℝ → ℝ → ℂ
  fx : ℝ → ℝ → ℂ
  fxx : ℝ → ℝ → ℂ
  cont : Continuous (Function.uncurry f)
  ca : Continuous (Function.uncurry fa)
  cx : Continuous (Function.uncurry fx)
  cxx : Continuous (Function.uncurry fxx)
  da : ∀ a x, HasDerivAt (fun b => f b x) (fa a x) a
  dx : ∀ a x, HasDerivAt (f a) (fx a x) x
  dxx : ∀ a x, HasDerivAt (fx a) (fxx a x) x

def wave (a x : ℝ) := Complex.exp ((x:ℂ) * Complex.I + (a:ℂ)/2)

def waveTest : Test where
  f := wave
  fa a x := wave a x / 2
  fx a x := wave a x * Complex.I
  fxx a x := -wave a x
  cont := by unfold Function.uncurry wave; fun_prop
  ca := by unfold Function.uncurry wave; fun_prop
  cx := by unfold Function.uncurry wave; fun_prop
  cxx := by unfold Function.uncurry wave; fun_prop
  da a x := by
    have hd := ((hasDerivAt_id' a).ofReal_comp.div_const (2:ℂ)).const_add ((x:ℂ) * Complex.I)
    simpa [wave,div_eq_mul_inv] using! hd.cexp
  dx a x := by
    have hd := ((hasDerivAt_id' x).ofReal_comp.mul_const Complex.I).add_const ((a:ℂ)/2)
    simpa [wave] using! hd.cexp
  dxx a x := by
    have hd := ((hasDerivAt_id' x).ofReal_comp.mul_const Complex.I).add_const ((a:ℂ)/2)
    simpa [wave,mul_assoc] using! hd.cexp.mul_const Complex.I

def Test.drift (f : Test) (a x : ℝ) := f.fa a x + f.fxx a x / 2

theorem drift_cancel (a x : ℝ) : waveTest.drift a x = 0 := by
  change wave a x / 2 + -wave a x / 2 = 0
  ring

def integrator (q : ℝ≥0 → ℝ) (hm : Monotone q) (hc : Continuous q) :
    StieltjesFunction ℝ where
  toFun s := q s.toNNReal
  mono' := fun _ _ h => hm (Real.toNNReal_mono h)
  right_continuous' _ := (hc.comp continuous_real_toNNReal).continuousWithinAt

theorem charge (q : ℝ≥0 → ℝ) (hm : Monotone q) (hc : Continuous q)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (integrator q hm hc).measure.real (Ioc (s:ℝ) t) = q t - q s := by
  rw [Measure.real,StieltjesFunction.measure_Ioc]
  change (ENNReal.ofReal (q (t:ℝ).toNNReal - q (s:ℝ).toNNReal)).toReal = _
  rw [Real.toNNReal_coe,Real.toNNReal_coe,ENNReal.toReal_ofReal (sub_nonneg.mpr (hm hst))]

def corrected (f : Test) (X : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → ℝ)
    (hm : Monotone q) (hc : Continuous q) (t : ℝ≥0) (ω : Ω) :=
  f.f (q t) (X t ω) - ∫ r in Ioc (0:ℝ) t, f.drift (q r.toNNReal) (X r.toNNReal ω)
    ∂(integrator q hm hc).measure

omit m in
theorem wave_corrected (X : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → ℝ)
    (hm : Monotone q) (hc : Continuous q) :
    corrected waveTest X q hm hc = fourier X q := by
  funext t ω
  simp only [corrected,drift_cancel,integral_zero,sub_zero]
  rfl

/-- External continuous Itô theorem still required. The test, state, and
clock are universally quantified. No density or change of law is implicit. -/
def ItoRule (F : Filtration ℝ≥0 m) (P : Measure Ω) : Prop :=
  ∀ (X : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → ℝ) (hm : Monotone q) (hc : Continuous q),
    q 0 = 0 → Adapted F X → (∀ᵐ ω ∂P, Continuous (fun t => X t ω)) →
    Locally (fun Z => Martingale Z F P) F X P →
    Locally (fun Z => Martingale Z F P) F (fun t ω => X t ω ^ 2 - q t) P →
    ∀ f : Test, Locally (fun Z => Martingale Z F P) F (corrected f X q hm hc) P

theorem from_coordinates {M : Fin d → ℝ≥0 → Ω → ℝ} {B : Fin d → NoiseSet}
    (hi : ItoRule F P) (h : Coordinates M B F P)
    (hz : ∀ i, M i 0 = 0) (ha : ∀ i, Adapted F (M i))
    (hx : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => M i t ω))
    (hq : ∀ c, Continuous (quad (clock B) c)) :
    WhiteTests M B F P := by
  refine ⟨ha,fun c => ?_⟩
  obtain ⟨hm,hs⟩ := h.local_pair hz c
  rw [← wave_corrected _ _ (clock_mono B c) (hq c)]
  apply hi _ _ _ _ _ _ _ hm hs
  · simp [quad,clock_zero]
  · intro t
    exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (ha i t)
  · filter_upwards [ae_all_iff.mpr hx] with ω hw
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hw i)

#print axioms from_coordinates
end Theory05.Walsh
