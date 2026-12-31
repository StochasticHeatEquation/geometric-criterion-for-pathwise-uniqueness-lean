import Unified.CoupleEquation
import Unified.RenewClock

/-! A nonnegative coefficient is itself the amplitude of a linear noise
integrand. The density of the process is still the original field. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Gaussian Stable Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {b : ℝ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}


def amp (b : ℝ → ℝ → ℝ) (u : Paths.Field Ω) : Paths.Field Ω :=
  fun t ω y => (b y (u t ω y)).toNNReal

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem amp_pred (hb : Measurable (Function.uncurry b))
    (hu : Paths.PredictableField F.predictable u) :
    Paths.PredictableField F.predictable (amp b u) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  exact (hb.comp (measurable_snd.prodMk (NNReal.continuous_coe.measurable.comp h))).real_toNNReal

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem path_random {α : ℝ} (h : Paths.PathData P F α μ X u) :
    RandomPaths P F α (fun _ => μ) X u :=
  ⟨h.adapted,h.initial,h.cadlag,h.gaussian,h.predictable,h.leftDensity⟩

theorem WhiteEquation.amp_equation (h : WhiteEquation W b μ X u)
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (f : ℝ → ℝ) (hf : IsTest f) :
    ∃ (hp : PredictableField F (integrand 1 (amp b u) (fun p => f p.2)))
      (hl : LocallySquareIntegrable P (integrand 1 (amp b u) (fun p => f p.2))),
      Dynamics P (fun _ => μ) X f (fun t ω => Real.sqrt 2 * localIntegral W hp hl t ω) := by
  have he : integrand 1 (amp b u) (fun p => f p.2) = testField b u f := by
    funext t ω x
    simp only [integrand,amp,testField,Real.rpow_one,Real.coe_toNNReal _ (hn _ _)]
  rw [he]
  exact h.equation f hf

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem JumpEquation.amp_equation (h : JumpEquation D b μ X u)
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (f : ℝ → ℝ) (hf : IsTest f) :
    ∃ I, Compensated D (fun z => markField 1 (amp b u) f z.1 z.2) I ∧
      Dynamics P (fun _ => μ) X f I := by
  have he : (fun z : Ω × Point => markField 1 (amp b u) f z.1 z.2) = markTest b u f := by
    funext z
    simp only [markField,amp,markTest,testField,Real.rpow_one,Real.coe_toNNReal _ (hn _ _)]
  rw [he]
  exact h.equation f hf

end Unified.Couple
