import Unified.Local16.HitOscillationGlue14
import Mathlib.Probability.Martingale.OptionalSampling
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace SHEG14.FirstHit
open Unified Unified.Local16 Unified.Local16.Window05

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {r : ℝ≥0} {S E : Set Ω} {p : ℝ}

/-- Evaluate the true conditional indicator bound before dropping the
oscillation event, at the deterministic cut and on any past event S. -/
theorem event_measure_le_of_conditional (hS : MeasurableSet[F r] S)
    (hE : MeasurableSet E) (hp : 0 ≤ p)
    (h : ∀ᵐ ω ∂P.restrict S, P[E.indicator (fun _ => (1:ℝ)) | F r] ω ≤ p) :
    P (S∩E) ≤ ENNReal.ofReal p * P S := by
  have hi : Integrable (E.indicator (fun _ => (1:ℝ))) P := (integrable_const _).indicator hE
  have hj := (integrable_condExp (μ:=P) (m:=F r) (f:=E.indicator (fun _ => (1:ℝ)))).restrict (s:=S)
  have hb := integral_mono_ae hj (integrable_const p) h
  rw [setIntegral_condExp (F.le r) hi hS, setIntegral_indicator hE,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one] at hb
  have hh := ENNReal.ofReal_le_ofReal hb
  rw [Measure.real,Measure.real,ENNReal.ofReal_toReal (measure_ne_top P (S∩E)),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (measure_ne_top P S)] at hh
  simpa only [mul_comm] using hh

/-- Pointwise conditions retained by the exact first-hit and good mass event. -/
theorem first_good_on_S {X Y : Paths.Process Ω} {γ α : ℝ} (g : PaperGrid)
    (x R H0 c0 C0 C1 A : ℝ) (i : Fin (g.J (massPower α γ)))
    (hS : S ⊆ first (g.H α γ X Y x R H0 c0 C0 C1 A) i ∩
      goodMass X Y (g.v (massPower α γ) i) g.η) {ω : Ω} (hw : ω ∈ S) :
    obs Y (g.v (massPower α γ) i) (fullBall x R g.q) ω ≤ C1*g.η ∧
    HeatStart.evolve (Y (g.v (massPower α γ) i) ω) (2*g.q) x ≤ C1*(g.q:ℝ)^(k α γ) ∧
    massDifference X Y ω (g.v (massPower α γ) i) ≤ g.η := by
  have h := hS hw
  exact ⟨h.1.1.1.2.1,h.1.1.1.2.2,h.2⟩

#print axioms event_measure_le_of_conditional
#print axioms first_good_on_S
end SHEG14.FirstHit
