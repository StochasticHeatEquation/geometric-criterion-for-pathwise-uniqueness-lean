import Unified.Local16.RemainderMean

/-! Integrate both sides of the centered generator with the positive
Laplace weight. The price is infinite at zero and the product uses 0·∞=0. -/
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {M : Ω → ℝ} {s t : ℝ≥0}

def wt (c : ℝ) := ENNReal.ofReal ((c^2)⁻¹)

theorem mix_entropy (hm : Measurable M) (hn : ∀ᵐ ω ∂P, 0 ≤ M ω) :
    (∫⁻ c in Ioi (0:ℝ), wt c * ∫⁻ ω, ENNReal.ofReal (remainderTest (M ω) c) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (entropy (M ω)) ∂P := by
  let K := fun c ω => ENNReal.ofReal (remainderTest (M ω) c / c^2)
  have hk : Measurable (Function.uncurry K) := by unfold K Function.uncurry remainderTest; fun_prop
  calc
    _ = ∫⁻ c in Ioi (0:ℝ), ∫⁻ ω, K c ω ∂P := by
      refine lintegral_congr fun c => ?_
      rw [← lintegral_const_mul' _ _ (show wt c ≠ ∞ from ENNReal.ofReal_ne_top)]
      refine lintegral_congr fun ω => ?_
      unfold wt K
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg c)),div_eq_mul_inv,mul_comm]
    _ = _ := by
      rw [lintegral_lintegral_swap hk.aemeasurable]
      exact lintegral_congr_ae (hn.mono fun _ h => entropy_integral h)

theorem entropyPrice_meas (a : Index) : Measurable (entropyPrice a) := by
  have h : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (exp (-(z.2*z.1)) * z.2^a.val / z.2^2)) := by fun_prop
  exact h.lintegral_prod_right' (ν := volume.restrict (Ioi 0))

theorem scale_price (a : Index) {c : ℝ} (hc : 0 < c) (x : ℝ) (u : ℝ≥0∞) :
    wt c * (ENNReal.ofReal (exp (-(c*x))) * ENNReal.ofReal (c^a.val * u.toReal)) =
      ENNReal.ofReal (exp (-(c*x)) * c^a.val / c^2) * ENNReal.ofReal u.toReal := by
  unfold wt
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

omit [IsFiniteMeasure P] in
theorem mix_product (a : Index) {L : Ω → ℝ} {f : Ω → ℝ≥0∞}
    (hl : Measurable L) (hf : Measurable f) (V : Measure Ω) [SFinite V] :
    (∫⁻ c in Ioi (0:ℝ), wt c * ∫⁻ z, ENNReal.ofReal (exp (-(c*L z))) *
      ENNReal.ofReal (c^a.val * (f z).toReal) ∂V) =
    ∫⁻ z, entropyPrice a (L z) * ENNReal.ofReal (f z).toReal ∂V := by
  let G := fun (c : ℝ) z => ENNReal.ofReal (exp (-(c*L z)) * c^a.val / c^2) *
    ENNReal.ofReal (f z).toReal
  have hg : Measurable (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  calc
    _ = ∫⁻ c in Ioi (0:ℝ), ∫⁻ z, G c z ∂V := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
      rw [← lintegral_const_mul' _ _ (show wt c ≠ ∞ from ENNReal.ofReal_ne_top)]
      exact lintegral_congr fun z => scale_price a hc (L z) (f z)
    _ = _ := by
      rw [lintegral_lintegral_swap hg.aemeasurable]
      exact lintegral_congr fun _ => lintegral_mul_const' _ _ ENNReal.ofReal_ne_top

theorem mix_price (a : Index) {L : ℝ≥0 × Ω → ℝ} {f : ℝ≥0 × Ω → ℝ≥0∞}
    (hl : Measurable L) (hf : Measurable f) (s t : ℝ≥0) :
    (∫⁻ c in Ioi (0:ℝ), wt c * ∫⁻ r in Ioc s t, ∫⁻ ω,
        ENNReal.ofReal (exp (-(c*L (r,ω)))) * ENNReal.ofReal (c^a.val * (f (r,ω)).toReal)
          ∂P ∂timeMeasure) =
      ∫⁻ r in Ioc s t, ∫⁻ ω, entropyPrice a (L (r,ω)) *
        ENNReal.ofReal (f (r,ω)).toReal ∂P ∂timeMeasure := by
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have hp : Measurable (fun z => entropyPrice a (L z) * ENNReal.ofReal (f z).toReal) :=
    ((entropyPrice_meas a).comp hl).mul hf.ennreal_toReal.ennreal_ofReal
  have h := mix_product a hl hf ((timeMeasure.restrict (Ioc s t)).prod P)
  refine Eq.trans ?_ (h.trans (lintegral_prod _ hp.aemeasurable))
  refine lintegral_congr fun c => ?_
  have hm : Measurable (fun z => ENNReal.ofReal (exp (-(c*L z))) *
      ENNReal.ofReal (c^a.val * (f z).toReal)) := by fun_prop
  exact congrArg (wt c * ·) (lintegral_prod _ hm.aemeasurable).symm

end Unified.Local16
