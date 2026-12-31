import Unified.Local16.Likelihood
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The equivalent law at a fixed horizon. The tangent inequality for
the ordinary exponential extracts the compensator from two-sided test
identities, without differentiating a random integral. -/
open MeasureTheory Set Filter Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem compensate_of_exp {X B : Ω → ℝ}
    (hx : Integrable X P) (hb : Integrable B P)
    (he : ∀ r : ℝ, Integrable (fun ω => Real.exp (r * X ω - (Real.exp r - 1) * B ω)) P ∧
      (∫ ω, Real.exp (r * X ω - (Real.exp r - 1) * B ω) ∂P) = 1) :
    (∫ ω, X ω ∂P) = ∫ ω, B ω ∂P := by
  let x := ∫ ω, X ω ∂P
  let b := ∫ ω, B ω ∂P
  let f := fun r => r * x - (Real.exp r - 1) * b
  have hm : IsLocalMax f 0 := by
    refine Eventually.of_forall fun r => ?_
    have h := integral_mono (((hx.const_mul r).sub (hb.const_mul (Real.exp r - 1))).add
      (integrable_const (1 : ℝ))) (he r).1 (fun _ => Real.add_one_le_exp _)
    simp only [Pi.add_apply, Pi.sub_apply] at h
    rw [integral_add (f := fun ω => r * X ω - (Real.exp r - 1) * B ω)
      ((hx.const_mul r).sub (hb.const_mul (Real.exp r - 1))) (integrable_const _),
      integral_sub (hx.const_mul r) (hb.const_mul _), integral_const_mul, integral_const_mul,
      (he r).2] at h
    simp only [f, x, b, Real.exp_zero, sub_self, zero_mul]
    simpa using h
  have hd : HasDerivAt f (x - b) 0 := by
    have hd' := (((hasDerivAt_id' (0 : ℝ)).mul_const x).sub
      (((Real.hasDerivAt_exp 0).sub_const 1).mul_const b))
    simp only [Real.exp_zero, one_mul] at hd'
    exact hd'
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero hd)

namespace Control
variable {a : Index} (c : Control a) {l : ℝ} {u : Paths.Field Ω} {F : Filtration ℝ≥0 m}
  [F.IsComplete P] (D : MarkedPRM a P F) (hl : 0 < l)
  (hu : Paths.PredictableField F.predictable u) (hb : ∀ z, |c.field l u z| ≤ 1 / 2)

def law (t : ℝ≥0) := P.withDensity (fun ω => ENNReal.ofReal (c.likelihood D hl hu hb t ω))

theorem likelihood_meas (t : ℝ≥0) : Measurable (c.likelihood D hl hu hb t) :=
  ((c.logIntegral_spec D hl hu hb).laplace_adapted t).mono (F.le t) le_rfl

theorem law_initial (t : ℝ≥0) {E : Set Ω} (hE : MeasurableSet[F 0] E) :
    c.law D hl hu hb t E = P E := by
  rw [law, withDensity_apply _ (F.le 0 _ hE),
    ← ofReal_integral_eq_lintegral_ofReal
      ((c.likelihood_martingale D hl hu hb).integrable t).integrableOn
      (ae_of_all _ fun ω => (c.likelihood_pos D hl hu hb t ω).le),
    c.likelihood_initial D hl hu hb t hE, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem law_probability (t : ℝ≥0) : IsProbabilityMeasure (c.law D hl hu hb t) :=
  ⟨(c.law_initial D hl hu hb t MeasurableSet.univ).trans measure_univ⟩

theorem law_ae (t : ℝ≥0) {p : Ω → Prop} :
    (∀ᵐ ω ∂c.law D hl hu hb t, p ω) ↔ ∀ᵐ ω ∂P, p ω := by
  rw [law, ae_withDensity_iff (c.likelihood_meas D hl hu hb t).ennreal_ofReal]
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, c.likelihood_pos D hl hu hb t,
    true_implies]

theorem law_integral (t : ℝ≥0) (f : Ω → ℝ) :
    (∫ ω, f ω ∂c.law D hl hu hb t) = ∫ ω, c.likelihood D hl hu hb t ω * f ω ∂P := by
  rw [law, integral_withDensity_eq_integral_toReal_smul
    (c.likelihood_meas D hl hu hb t).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (c.likelihood_pos D hl hu hb t _).le, smul_eq_mul]

theorem law_integrable (t : ℝ≥0) (f : Ω → ℝ) :
    Integrable f (c.law D hl hu hb t) ↔ Integrable (fun ω => c.likelihood D hl hu hb t ω * f ω) P := by
  rw [law, integrable_withDensity_iff_integrable_smul'
    (c.likelihood_meas D hl hu hb t).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (c.likelihood_pos D hl hu hb t _).le, smul_eq_mul]

end Control
end Unified.Local16
