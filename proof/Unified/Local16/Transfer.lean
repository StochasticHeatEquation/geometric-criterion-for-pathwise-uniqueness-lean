import Unified.Local16.Law
import Unified.Local16.Second

/-! Return to the original law, as in the last step of the candidate proof.
The event itself and the tilted lower bound are supplied by later estimates. -/
open MeasureTheory Set Filter Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)

theorem law_real (t : ℝ≥0) {E : Set Ω} (hE : MeasurableSet E) :
    (c.law D hl hu hb t).real E = ∫ ω in E, c.likelihood D hl hu hb t ω ∂P := by
  rw [law, withDensity_real_apply_eq_integral
    (c.likelihood_meas D hl hu hb t).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ _ => ENNReal.ofReal_lt_top) hE.nullMeasurableSet]
  simp only [ENNReal.toReal_ofReal (c.likelihood_pos D hl hu hb t _).le]

theorem law_consistent {s t : ℝ≥0} (hst : s ≤ t) {E : Set Ω} (hE : MeasurableSet[F s] E) :
    c.law D hl hu hb s E = c.law D hl hu hb t E := by
  have hm := F.le s _ hE
  have he := (c.likelihood_martingale D hl hu hb).setIntegral_eq hst hE
  rw [law, law, withDensity_apply _ hm, withDensity_apply _ hm,
    ← ofReal_integral_eq_lintegral_ofReal
      ((c.likelihood_martingale D hl hu hb).integrable s).integrableOn
      (ae_of_all _ fun ω => (c.likelihood_pos D hl hu hb s ω).le),
    ← ofReal_integral_eq_lintegral_ofReal
      ((c.likelihood_martingale D hl hu hb).integrable t).integrableOn
      (ae_of_all _ fun ω => (c.likelihood_pos D hl hu hb t ω).le), he]

theorem transfer (t : ℝ≥0) {E : Set Ω} (hE : MeasurableSet E) :
    ((c.law D hl hu hb t).real E) ^ 2 ≤ Real.exp ((t : ℝ) * c.cap l) * P.real E := by
  let Z := c.likelihood D hl hu hb t
  let M := Real.exp ((t : ℝ) * c.cap l)
  let q := ∫ ω in E, Z ω ∂P
  have hm : 0 < M := Real.exp_pos _
  have hi : IntegrableOn Z E P := ((c.likelihood_martingale D hl hu hb).integrable t).integrableOn
  have hs : Integrable (fun ω => Z ω ^ 2) P := (c.likelihood_second D hl hu hb t).1
  have he : (∫ ω in E, Z ω ^ 2 ∂P) ≤ M :=
    (setIntegral_le_integral hs (ae_of_all _ fun _ => sq_nonneg _)).trans
      (c.likelihood_second D hl hu hb t).2
  have ht : (2 * M * q) * q ≤ M ^ 2 * P.real E + q ^ 2 * ∫ ω in E, Z ω ^ 2 ∂P := by
    have hu : IntegrableOn (fun _ => M ^ 2) E P := integrableOn_const (measure_ne_top P E)
    have hv := (hs.integrableOn (s := E)).const_mul (q ^ 2)
    have hx : (∫ ω in E, (2 * M * q) * Z ω ∂P) ≤
        ∫ ω in E, M ^ 2 + q ^ 2 * Z ω ^ 2 ∂P := by
      refine integral_mono (hi.const_mul _) (hu.add hv) fun ω => ?_
      change 2 * M * q * Z ω ≤ M ^ 2 + q ^ 2 * Z ω ^ 2
      nlinarith [sq_nonneg (M - q * Z ω)]
    rw [integral_add hu hv, integral_const_mul, integral_const_mul,
      setIntegral_const, smul_eq_mul, mul_comm (P.real E)] at hx
    exact hx
  rw [c.law_real D hl hu hb t hE]
  change q ^ 2 ≤ M * P.real E
  apply le_of_mul_le_mul_left _ hm
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg q)]

theorem transfer_half (t : ℝ≥0) {E : Set Ω} (hE : MeasurableSet E)
    (hq : 1 / 2 ≤ (c.law D hl hu hb t).real E) :
    1 / (4 * Real.exp ((t : ℝ) * c.cap l)) ≤ P.real E := by
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [c.transfer D hl hu hb t hE]

end Unified.Local16.Control
