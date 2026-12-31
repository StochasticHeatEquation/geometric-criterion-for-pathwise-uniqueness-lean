import Unified.Local16.EntropyBalance

/-! Real-valued Bayes projection for events of the original filtration.
The formula still holds where the density vanishes under the original law. -/
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ}
  {s T : ℝ≥0} {B : Set Ω} {d : ℝ}

theorem real_project (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hs : s ≤ T) (hB : MeasurableSet[F s] B) {f : Ω → ℝ} (hf : Measurable[F s] f) :
    (∫ ω in B, f ω ∂Bias.law P Z T) = ∫ ω in B, Z s ω * f ω ∂P := by
  have he : (Bias.law P Z T).trim (F.le s) = (Bias.law P Z s).trim (F.le s) := by
    apply @Measure.ext Ω (F s)
    intro S hS
    rw [trim_measurableSet_eq _ hS,trim_measurableSet_eq _ hS,
      Bias.event hm hn hs hS,Bias.event hm hn le_rfl hS]
  have hg := (hf.indicator hB).stronglyMeasurable
  have hb := F.le s _ hB
  rw [← integral_indicator hb,integral_trim (F.le s) hg,he,← integral_trim _ hg,
    Bias.law,integral_withDensity_eq_integral_toReal_smul
      ((hm.1 s).measurable.mono (F.le s) le_rfl).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_indicator hb]
  apply integral_congr_ae
  filter_upwards [hn] with ω hw
  by_cases h : ω ∈ B <;> simp [h,ENNReal.toReal_ofReal (hw s),smul_eq_mul]

theorem entropy_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ entropy x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,entropy]
  have he := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr h)) hx
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ h.ne'] at he
  unfold entropy
  linarith

theorem center_log {x : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    d * (x/d * Real.log (x/d)) = entropy x - (log d - 1) * x - 1 := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,entropy]
  rw [← mul_assoc,mul_div_cancel₀ _ hd.ne',Real.log_div h.ne' hd.ne',entropy]
  ring

theorem project_log_mean {M : ℝ≥0 → Ω → ℝ}
    (hm : Martingale M F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ M t ω)
    (hd : 0 < d) (hs : s ≤ T) (hB : MeasurableSet[F s] B)
    (hfin : (∫⁻ ω, ENNReal.ofReal (entropy (M s ω)) ∂P) < ∞) :
    let Y := fun t ω => M t ω / d
    let Q := Bias.law P Y T
    d * (∫ ω in B, log (Y s ω) ∂Q) =
      (∫⁻ ω in B, ENNReal.ofReal (entropy (M s ω)) ∂P).toReal -
      (log d - 1) * (∫ ω in B, M s ω ∂P) - P.real B := by
  intro Y Q
  have hy : Martingale Y F P := by
    have h := hm.smul (d⁻¹)
    convert h using 1
    funext t ω
    simp [Y,div_eq_mul_inv,mul_comm]
  have hy' : ∀ᵐ ω ∂P, ∀ r, 0 ≤ Y r ω := hn.mono fun _ h r => div_nonneg (h r) hd.le
  have hm' : Measurable (M s) := (hm.1 s).measurable.mono (F.le s) le_rfl
  have he : Measurable (fun ω => entropy (M s ω)) := by unfold entropy; fun_prop
  have hp : ∀ᵐ ω ∂P, 0 ≤ entropy (M s ω) := hn.mono fun _ hw => entropy_nonneg (hw s)
  have hi : Integrable (fun ω => entropy (M s ω)) P := by
    refine ⟨he.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
    filter_upwards [hp] with ω hw
    rw [Real.norm_of_nonneg hw]
  have hc : Integrable (fun ω => (log d - 1) * M s ω) P :=
    (hm.integrable s).const_mul _
  have ha : (∫ ω in B, entropy (M s ω) ∂P) =
      (∫⁻ ω in B, ENNReal.ofReal (entropy (M s ω)) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hp) he.aestronglyMeasurable
  unfold Q
  rw [real_project hy hy' hs hB (hy.1 s).measurable.log,← integral_const_mul,← ha]
  calc
    _ = ∫ ω in B, entropy (M s ω) - (log d - 1) * M s ω - 1 ∂P := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hn] with ω hw
      exact center_log (hw s) hd
    _ = _ := by
      have hsub : Integrable (fun ω => entropy (M s ω) - (log d - 1) * M s ω) P := hi.sub hc
      rw [integral_sub hsub.integrableOn (integrable_const (1:ℝ)),
        integral_sub hi.integrableOn hc.integrableOn,integral_const_mul,setIntegral_const]
      simp

end Unified.Local16
