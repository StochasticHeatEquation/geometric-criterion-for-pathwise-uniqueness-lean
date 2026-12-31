import Unified.Local16.EntropyRate

/-! Equality of the two entropy source integrals. First discard only
sets where a proven finite integral has an infinite integrand. -/
open MeasureTheory ProbabilityTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {A : Set ℝ} {ξ γ : ℝ} {s t : ℝ≥0}

def priceField (a : Index) (L : ℝ≥0 × Ω → ℝ) (H : Ω → ℝ≥0 → ℝ → ℝ) (z : ℝ≥0 × Ω) :=
  entropyPrice a (L z) * ENNReal.ofReal (powerRate a H z).toReal

theorem convert_price [IsFiniteMeasure P]
    (hl : Measurable (leftGap X Y))
    (hf : Measurable (powerRate a (positiveGap A ξ γ u v)))
    (hb : ∀ᵐ ω ∂P, amplitudeClock a (positiveGap A ξ γ u v) 0 t ω < ∞)
    (hc : (∫⁻ r in Ioc s t, ∫⁻ ω, priceField a (leftGap X Y) (positiveGap A ξ γ u v) (r,ω)
      ∂P ∂timeMeasure) < ∞) :
    let R := relative A ξ γ X Y u v
    let L := leftGap X Y
    (∫⁻ r in Ioc s t, ∫⁻ ω, priceField a L (positiveGap A ξ γ u v) (r,ω) ∂P ∂timeMeasure) =
      ENNReal.ofReal (c₁ a) * ∫⁻ ω, ∫⁻ r in Ioc s t, ENNReal.ofReal (L (r,ω)) *
        powerRate a R (r,ω) ∂timeMeasure ∂P := by
  intro R L
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  let H := positiveGap A ξ γ u v
  let g := priceField a L H
  have hg : Measurable g :=
    ((entropyPrice_meas a).comp hl).mul hf.ennreal_toReal.ennreal_ofReal
  have hs : (∫⁻ r in Ioc s t, ∫⁻ ω, g (r,ω) ∂P ∂timeMeasure) =
      ∫⁻ ω, ∫⁻ r in Ioc s t, g (r,ω) ∂timeMeasure ∂P :=
    lintegral_lintegral_swap (f := fun r ω => g (r,ω)) hg.aemeasurable
  rw [hs] at hc ⊢
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm : Measurable (fun ω => ∫⁻ r in Ioc s t, g (r,ω) ∂timeMeasure) :=
    hg.lintegral_prod_left'
  apply lintegral_congr_ae
  filter_upwards [hb,ae_lt_top hm hc.ne] with ω hf' hc'
  have hsub : (∫⁻ r in Ioc s t, powerRate a H (r,ω) ∂timeMeasure) < ∞ :=
    (lintegral_mono_set (Ioc_subset_Ioc_left (show 0 ≤ s from bot_le))).trans_lt hf'
  have h₁ : Measurable (fun r => powerRate a H (r,ω)) := hf.comp measurable_prodMk_right
  have h₂ : Measurable (fun r => g (r,ω)) := hg.comp measurable_prodMk_right
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_lt_top h₁ hsub.ne,ae_lt_top h₂ hc'.ne] with r hr hr'
  exact entropy_rate_eq a X Y H R (r,ω) (relative_rate_eq a) hr hr'

end Unified.Local16
