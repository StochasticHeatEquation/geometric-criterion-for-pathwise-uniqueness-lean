import Unified.Local16.FractionMix

/-! Complement the exponential generator before taking its mixture.
No subtraction of infinite integrals occurs. -/
open MeasureTheory Set Filter Real Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem complement_mean {c : ℝ} (hc : 0 ≤ c) {X Y : Ω → ℝ}
    (hx : Measurable X) (hy : Measurable Y)
    (hn : ∀ᵐ ω ∂P, 0 ≤ X ω ∧ 0 ≤ Y ω) {J : ℝ≥0∞}
    (he : (∫⁻ ω, ENNReal.ofReal (exp (-(c*Y ω))) ∂P) =
      (∫⁻ ω, ENNReal.ofReal (exp (-(c*X ω))) ∂P) + J) :
    (∫⁻ ω, ENNReal.ofReal (1 - exp (-(c*X ω))) ∂P) =
      (∫⁻ ω, ENNReal.ofReal (1 - exp (-(c*Y ω))) ∂P) + J := by
  have h {Z : Ω → ℝ} (hm : Measurable Z) (hp : ∀ᵐ ω ∂P, 0 ≤ Z ω) :
      (∫⁻ ω, ENNReal.ofReal (1 - exp (-(c*Z ω))) ∂P) +
      (∫⁻ ω, ENNReal.ofReal (exp (-(c*Z ω))) ∂P) = P univ := by
    have hme : Measurable (fun ω => ENNReal.ofReal (exp (-(c*Z ω)))) := by fun_prop
    rw [← lintegral_add_right _ hme,← one_mul (P univ),← lintegral_const]
    refine lintegral_congr_ae (hp.mono fun ω hw => ?_)
    dsimp only
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hc hw)))) (exp_pos _).le,sub_add_cancel,ENNReal.ofReal_one]
  have h₁ := h hx (hn.mono fun _ h => h.1)
  have h₂ := h hy (hn.mono fun _ h => h.2)
  have hf := (ENNReal.add_lt_top.mp (h₁.trans_lt (measure_lt_top P univ))).2
  apply (ENNReal.add_left_inj hf.ne).mp
  rw [h₁,add_assoc,add_comm J,← he,h₂]

theorem frac_source (a : Index) (q : ℝ) {L : ℝ≥0 × Ω → ℝ} {f : ℝ≥0 × Ω → ℝ≥0∞}
    (hl : Measurable L) (hf : Measurable f) (s t : ℝ≥0) :
    (∫⁻ c in Ioi (0:ℝ), fracWt q c * ∫⁻ r in Ioc s t, ∫⁻ ω,
        ENNReal.ofReal (exp (-(c*L (r,ω)))) * ENNReal.ofReal (c^a.val * (f (r,ω)).toReal)
          ∂P ∂timeMeasure) =
      ∫⁻ r in Ioc s t, ∫⁻ ω, fracPrice a q (L (r,ω)) *
        ENNReal.ofReal (f (r,ω)).toReal ∂P ∂timeMeasure := by
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  let V := (timeMeasure.restrict (Ioc s t)).prod P
  let G := fun (c : ℝ) z => ENNReal.ofReal (c^(a.val-q-1) * exp (-(c*L z))) *
    ENNReal.ofReal (f z).toReal
  have hg : Measurable (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  have hp : Measurable (fun z => fracPrice a q (L z) * ENNReal.ofReal (f z).toReal) :=
    ((fracPrice_meas a q).comp hl).mul hf.ennreal_toReal.ennreal_ofReal
  calc
    _ = ∫⁻ c in Ioi (0:ℝ), ∫⁻ z, G c z ∂V := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with c hc
      have hm : Measurable (fun z => ENNReal.ofReal (exp (-(c*L z))) *
          ENNReal.ofReal (c^a.val * (f z).toReal)) := by fun_prop
      rw [← lintegral_prod _ hm.aemeasurable,← lintegral_const_mul' _ _
        (show fracWt q c ≠ ∞ from ENNReal.ofReal_ne_top)]
      exact lintegral_congr fun z => frac_scale a q hc (L z) (f z)
    _ = _ := by
      rw [lintegral_lintegral_swap hg.aemeasurable,← lintegral_prod _ hp.aemeasurable]
      exact lintegral_congr fun _ => lintegral_mul_const' _ _ ENNReal.ofReal_ne_top

end Unified.Local16
