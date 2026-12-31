import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Ring

/-! Complex Fourier exponentials and conditional increments under the new law. -/
noncomputable section
namespace Theory05.Levy
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {q : ℝ≥0 → ℝ}

def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)
def normal (v : ℝ) : ℂ := Complex.exp (-(v:ℂ) / 2)
def fourier (X : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) : ℂ :=
  Complex.exp ((X t ω : ℂ) * Complex.I + (q t : ℂ) / 2)
def step (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) := phase (X t ω - X s ω)

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by simp [phase,Complex.norm_exp]

theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl

theorem normal_add (x y : ℝ) : normal (x+y) = normal x * normal y := by
  simp only [normal,Complex.ofReal_add,← Complex.exp_add]
  congr 1
  ring

omit [IsProbabilityMeasure P] in
theorem cond_mul {s : ℝ≥0} {Y Z : Ω → ℂ} (hY : StronglyMeasurable[F s] Y)
    (hi : Integrable (fun ω => Y ω * Z ω) P) (hZ : Integrable Z P) :
    P[fun ω => Y ω * Z ω | F s] =ᵐ[P] fun ω => Y ω * P[Z | F s] ω :=
  condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hY hi hZ

omit m in
theorem step_factor (X : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → ℝ) (s t : ℝ≥0) (ω : Ω) :
    step X s t ω = normal (q t - q s) / fourier X q s ω * fourier X q t ω := by
  simp only [step,phase,normal,fourier,Complex.ofReal_sub,← Complex.exp_sub,← Complex.exp_add]
  congr 1
  ring

omit [IsProbabilityMeasure P] in
theorem step_meas (h : Martingale (fourier X q) F P) {s t : ℝ≥0} (hst : s ≤ t) :
    StronglyMeasurable[F t] (step X s t) := by
  have hs := (h.stronglyAdapted s).measurable.mono (F.mono hst) le_rfl
  rw [show step X s t = _ from funext (step_factor X q s t)]
  exact ((measurable_const.div hs).mul (h.stronglyAdapted t).measurable).stronglyMeasurable

theorem step_int (h : Martingale (fourier X q) F P) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (step X s t) P :=
  (integrable_const (1:ℝ)).mono' ((step_meas h hst).mono (F.le t)).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_phase _).le)

theorem conditional_step (h : Martingale (fourier X q) F P) {s t : ℝ≥0} (hst : s ≤ t) :
    P[step X s t | F s] =ᵐ[P] fun _ => normal (q t - q s) := by
  let w := fun ω => normal (q t - q s) / fourier X q s ω
  have hw : StronglyMeasurable[F s] w :=
    (measurable_const.div (h.stronglyAdapted s).measurable).stronglyMeasurable
  have he : step X s t = fun ω => w ω * fourier X q t ω := funext (step_factor X q s t)
  have hi := step_int h hst
  rw [he] at hi ⊢
  refine (cond_mul hw hi (h.integrable t)).trans ?_
  filter_upwards [h.condExp_ae_eq hst] with ω hω
  rw [hω]
  exact div_mul_cancel₀ _ (Complex.exp_ne_zero _)

theorem event_of_cond {s : ℝ≥0} {Y : Ω → ℂ} {z : ℂ}
    (hi : Integrable Y P) (h : P[Y | F s] =ᵐ[P] fun _ => z)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, Y ω ∂P) = (P.real A : ℂ) * z := by
  rw [← setIntegral_condExp (F.le s) hi hA]
  refine (integral_congr_ae (ae_restrict_of_ae h)).trans ?_
  rw [setIntegral_const,Complex.real_smul]

theorem event_step (h : Martingale (fourier X q) F P) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[F s] A) :
    (∫ ω in A, phase (X t ω - X s ω) ∂P) = (P.real A : ℂ) * normal (q t - q s) :=
  event_of_cond (step_int h hst) (conditional_step h hst) hA

#print axioms event_step
end Theory05.Levy
