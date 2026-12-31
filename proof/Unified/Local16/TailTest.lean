import Unified.Local16.TailScalar

/-! Test the fractional clock inequality against the appropriate initial
power and compare terminal masses on a lower-tail event. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {s t T : ℝ≥0} {B E : Set Ω}
  {M : ℝ≥0 → Ω → ℝ} {d q z : ℝ} {a : Index} {R : Ω → ℝ≥0 → ℝ → ℝ}

def powerMass (M : ℝ≥0 → Ω → ℝ) (q : ℝ) (t : ℝ≥0) (ω : Ω) :=
  ENNReal.ofReal ((M t ω)^q)

theorem tail_test (hq : 0 < q) (hq' : q < 1) (hr : (1-q) * (c₁ a/2) < fracRate a q)
    (hd : 0 < d) (hm : Adapted F M) (hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω)
    (hf : Measurable[F.predictable] (fracCost a q R))
    (hdis : Dissipates F P (powerMass M q) (fracCost a q R))
    (hst : s ≤ t) (hb : MeasurableSet[F s] B) (he : MeasurableSet E)
    (ht : ∀ ω ∈ E, 0 < M s ω ∧ 0 < M t ω ∧ amplitudeClock a R 0 t ω < ∞ ∧
      z < log (M s ω/d) - log (M t ω/d) + (c₁ a/2) *
        ((amplitudeClock a R 0 t ω).toReal - (amplitudeClock a R 0 s ω).toReal)) :
    (∫⁻ ω in E ∩ B, ENNReal.ofReal (M t ω) ∂P) ≤
      ENNReal.ofReal (exp (-(1-q)*z)) * ∫⁻ ω in B, ENNReal.ofReal (M s ω) ∂P := by
  have hw (r) : Measurable (powerMass M q r) :=
    (((hm r).mono (F.le r) le_rfl).pow_const q).ennreal_ofReal
  have hg : Measurable[F s] (powerMass M (1-q) s) := ((hm s).pow_const _).ennreal_ofReal
  have hpow : (∫⁻ ω in B, powerMass M q s ω * powerMass M (1-q) s ω ∂P) =
      ∫⁻ ω in B, ENNReal.ofReal (M s ω) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hn] with ω h
    unfold powerMass
    rcases (h s).eq_or_lt with hx|hx
    · rw [← hx,Real.zero_rpow hq.ne',ENNReal.ofReal_zero,zero_mul]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),← Real.rpow_add hx,
      add_sub_cancel,Real.rpow_one]
  have hl := back_weight hw hf hdis hst hb hg
  rw [hpow] at hl
  refine le_trans ?_ (mul_le_mul_right hl _)
  rw [← Measure.restrict_restrict he,← lintegral_indicator he,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  by_cases h : ω ∈ E
  · rw [indicator_of_mem h]
    obtain ⟨hx,hy,hA,hz⟩ := ht ω h
    exact tail_path hq hq' hr (hf.mono (SheTheorem.predictable_le_ambient F) le_rfl)
      hst hA hx hy hd hz
  · rw [indicator_of_notMem h]
    exact zero_le

theorem bias_mass_event (hd : 0 < d) (hm : Martingale (fun t ω => M t ω / d) F P)
    (hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω) (ht : t ≤ T) (hb : MeasurableSet[F t] B) :
    Bias.law P (fun t ω => M t ω / d) T B =
      (∫⁻ ω in B, ENNReal.ofReal (M t ω) ∂P) / ENNReal.ofReal d := by
  have h : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω / d :=
    hn.mono fun _ h r => div_nonneg (h r) hd.le
  rw [Bias.event hm h ht hb,ofReal_integral_eq_lintegral_ofReal (hm.integrable t).integrableOn
    (ae_restrict_of_ae (h.mono fun _ hw => hw t)),div_eq_mul_inv _ (ENNReal.ofReal d),
    ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hd).ne')]
  exact lintegral_congr fun ω => by rw [ENNReal.ofReal_div_of_pos hd,div_eq_mul_inv]

end Unified.Local16
