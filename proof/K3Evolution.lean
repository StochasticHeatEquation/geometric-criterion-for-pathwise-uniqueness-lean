import K3FromStrip
import Unified.RenewMild
import Unified.Theory05.TiltedConvolutionKernel


noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local19 Unified.Local19.AbsorptionSign Group13.Absorbing
open scoped NNReal ENNReal InnerProductSpace
namespace SHEUnified.K3.White
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {ι : Type*} [Countable ι]


open Unified.Local16 Theory05.Walsh
open scoped Unified.Conv
open Unified.Shift Unified.Gaussian
variable {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {V : WhiteNoise P (Unified.Shift.filtration hτ)}
    (hr : Unified.Shift.RectShift hτ W V)
include hr
theorem dyn {f : ℝ → ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ}
    (hp : PredictableField F H) (hl : LocallySquareIntegrable P H)
    (h : Dynamics P (fun _ => μ) X f (fun t ω => Real.sqrt 2 * localIntegral W hp hl t ω)) :
    Dynamics P (state τ X) (path τ X) f (fun t ω => Real.sqrt 2 *
      localIntegral V (realField hτ hp) (local_shift τ hl) t ω) := by
  apply Dynamics.restart h τ
  filter_upwards [hr.localIntegral_shift hp hl] with ω hw t
  exact (congrArg (Real.sqrt 2 * ·) (hw t)).trans (mul_sub ..)

theorem change_field {f : ℝ → ℝ} {H K : ℝ≥0 → Ω → ℝ → ℝ}
    (hp : PredictableField F H) (hl : LocallySquareIntegrable P H)
    (h : Dynamics P (fun _ => μ) X f (fun t ω => Real.sqrt 2 * localIntegral W hp hl t ω))
    (he : K = shiftH τ H) (hk : PredictableField (Unified.Shift.filtration hτ) K) :
    ∃ hl' : LocallySquareIntegrable P K,
      Dynamics P (state τ X) (path τ X) f
        (fun t ω => Real.sqrt 2 * localIntegral V hk hl' t ω) := by
  subst K
  exact ⟨local_shift τ hl,dyn hτ hr hp hl h⟩

set_option maxHeartbeats 240000 in
theorem fixed_evolution (sol : Gaussian.Solution W γ μ X u) :
    WhiteEvolution V γ (state τ X) (path τ X) (density τ u) := by
  have h := white_of_solution sol
  refine ⟨h.admissible,h.paths.restart hτ,?_⟩
  intro f hf
  have hp : PredictableField F (Gaussian.integrand γ u (fun p => f p.2)) :=
    predictable_integrand h.paths.predictable γ (hf.1.continuous.measurable.comp measurable_snd)
  have hk : PredictableField (Unified.Shift.filtration hτ) (Gaussian.integrand γ (density τ u) (fun p => f p.2)) :=
    predictable_integrand (h.paths.restart hτ).predictable γ (hf.1.continuous.measurable.comp measurable_snd)
  obtain ⟨hl,he⟩ := h.equation f hf
  exact change_field (f := f) (K:=Gaussian.integrand γ (density τ u) (fun p => f p.2)) hτ hr hp hl he rfl hk

#print axioms fixed_evolution
end SHEUnified.K3.White