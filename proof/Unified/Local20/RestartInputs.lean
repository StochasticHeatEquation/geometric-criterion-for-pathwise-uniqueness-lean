import Unified.RenewMild
import Unified.Local20.RawClock

/-! Use the very integrands in the weak restart theorems. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
open scoped Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {u : Paths.Field Ω}

def lifted (u : Paths.Field Ω) (ω : Ω) (p : ℝ × ℝ) : ℝ := u p.1.toNNReal ω p.2

def amplitude (γ : ℝ) (u : Paths.Field Ω) (ω : Ω) (p : ℝ × ℝ) :=
  lifted u ω p ^ γ

theorem lifted_pred (hu : Paths.PredictableField F.predictable u) :
    Tail.Pred F (readField (lifted u)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  simpa only [Function.comp_def,Tail.Pred,readField,lifted,Real.toNNReal_coe] using
    (NNReal.continuous_coe.measurable.comp h)

theorem amplitude_pred (hu : Paths.PredictableField F.predictable u) (γ : ℝ) :
    Tail.Pred F (readField (amplitude γ u)) :=
  (lifted_pred hu).comp (f := fun r => r ^ γ) (measurable_id.pow_const γ)

omit m in
theorem raw_amplitude (γ : ℝ) (u : Paths.Field Ω) :
    Conv.integrand 1 γ u = rawDriver (amplitude γ u) := by
  funext s ω z
  simp only [rawDriver,amplitude,lifted,Real.toNNReal_coe,Conv.integrand]

end Unified.Local20

#check Unified.Local20.raw_amplitude
#print axioms Unified.Local20.amplitude_pred
#print axioms Unified.Local20.raw_amplitude
