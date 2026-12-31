import Unified.Local16.RatioPower
import Unified.Local16.Projection
import Unified.Local16.UpperBound

/-! The log density is square integrable under the biased law at every
fixed time. The positive moment comes from the actual regularization. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real Unified.Stable Unified.Couple
  Unified.Tail
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

theorem log_square_power {x q : ℝ} (hx : 0 ≤ x) (hq : 1 < q) :
    x * (log x)^2 ≤ 4 + (((q-1)/2)^2)⁻¹ * x^q := by
  rcases hx.eq_or_lt with h|h
  · subst x
    rw [Real.zero_rpow (zero_lt_one.trans hq).ne']
    norm_num
  rcases le_total x 1 with h'|h'
  · have h₁ := Real.log_le_rpow_div (inv_nonneg.mpr hx) (show (0:ℝ) < 1/2 by norm_num)
    rw [Real.log_inv] at h₁
    have h₂ := pow_le_pow_left₀ (neg_nonneg.mpr (Real.log_nonpos hx h')) h₁ 2
    rw [neg_sq,div_pow,← Real.rpow_mul_natCast (inv_nonneg.mpr hx)] at h₂
    norm_num at h₂
    have hb := mul_le_mul_of_nonneg_left h₂ hx
    refine le_trans hb ?_
    have he : x * (x⁻¹ / ((1:ℝ)/2)^2) = 4 := by field_simp; ring
    have hp : 0 ≤ (((q-1)/2)^2)⁻¹ * x^q := by positivity
    norm_num at he ⊢
    linarith
  · let ε := (q-1)/2
    have he : 0 < ε := by unfold ε; linarith
    have h₁ := Real.log_le_rpow_div hx he
    calc
      _ ≤ x * (x^ε / ε)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg h') h₁ 2) hx
      _ = (ε^2)⁻¹ * x^q := by
        have heq : x^q = (x^ε)^2*x := by
          rw [show q = ε*2+1 by unfold ε; ring,Real.rpow_add_one h.ne',
            Real.rpow_mul hx,Real.rpow_two]
        rw [heq,div_pow]
        ring
      _ ≤ _ := le_add_of_nonneg_left (by norm_num)

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} {s T : ℝ≥0}

theorem bias_log_two {Z : ℝ≥0 → Ω → ℝ} {q : ℝ} (hm : Martingale Z F P)
    (hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ Z r ω) (hq : 1 < q) (hs : s ≤ T)
    (hp : (∫⁻ ω, peak (size Z) T ω ^ q ∂P) < ∞) :
    MemLp (fun ω => Real.log (Z s ω)) 2 (Bias.law P Z T) := by
  let C := (((q-1)/2)^2)⁻¹
  have hc : 0 ≤ C := by unfold C; positivity
  have hl : Measurable[F s] (fun ω => Real.log (Z s ω)) := (hm.1 s).measurable.log
  have ha : Measurable (fun ω => Real.log (Z s ω)) := hl.mono (F.le s) le_rfl
  rw [memLp_two_iff_integrable_sq ha.aestronglyMeasurable]
  refine ⟨(ha.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_ : ℝ))]
  rw [Bias.project hm hn hs (show Measurable[F s] (fun ω => ENNReal.ofReal
    ((Real.log (Z s ω))^2)) from (hl.pow_const 2).ennreal_ofReal)]
  have hf : (∫⁻ ω, ENNReal.ofReal 4 + ENNReal.ofReal C * peak (size Z) T ω ^ q ∂P) < ∞ := by
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp⟩
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hf
  filter_upwards [hn] with ω hw
  have hb : ENNReal.ofReal (Z s ω) ≤ peak (size Z) T ω := by
    have h : size Z s ω ≤ peak (size Z) T ω := le_iSup_of_le s (le_iSup_of_le hs le_rfl)
    simpa only [size,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hw s)] using h
  have h := ENNReal.ofReal_le_ofReal (log_square_power (hw s) hq)
  change ENNReal.ofReal _ ≤ ENNReal.ofReal (4 + C * Z s ω ^ q) at h
  rw [ENNReal.ofReal_mul (hw s),ENNReal.ofReal_add (by norm_num)
    (mul_nonneg hc (Real.rpow_nonneg (hw s) _)),ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_rpow_of_nonneg (hw s) (zero_lt_one.trans hq).le] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_right
    (ENNReal.rpow_le_rpow hb (zero_lt_one.trans hq).le) _))

theorem regularized_log_two [F.IsComplete P] [F.IsRightContinuous]
    (ha : MeasurableSet A) (hA : Bornology.IsBounded A) (hξ : 0 < ξ)
    (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (hx : JumpEquation D (shifted A ξ γ) μ X u) (hy : JumpEquation D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ r, (Y r ω : Measure ℝ) ≤ (X r ω : Measure ℝ))
    (hd : 0 < d) (hs : s ≤ T) :
    MemLp (fun ω => Real.log (ratio X Y d s ω)) 2 (Bias.law P (ratio X Y d) T) := by
  have hpos := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).trans_le hγ.1
  have hu := regularized_root ha (hA.measure_lt_top (μ := volume)).ne hξ hpos hγ.2 hx
  have hm := ratio_martingale hA hx hy hu (lower_root hξ hγ hx hy ho hu) d
  obtain ⟨q,hq,hqa,hprod⟩ := choose_power a hpos hγ.2
  exact bias_log_two hm (ratio_nonneg ho hd) hq hs
    (ratio_power ha hA hξ hpos hγ.2 hx ho hd hq.le hqa hprod T)

end Unified.Local16
