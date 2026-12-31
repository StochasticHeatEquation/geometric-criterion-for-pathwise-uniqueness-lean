import Unified.DotTakeover.Zoom.Clock
import ShortOriginalV8

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified
open Unified.Local16 Unified.Local16.ShortV8
open Unified.Local16.Strong (Fixed)
open scoped NNReal ENNReal
namespace Unified.DotTakeover.Zoom
universe v

theorem short_actual {α γ q : ℝ} (ha : RootAux.Admissible α γ)
    (hj : α*γ < q) (hq : q < α) :
    ∃ M : ℝ, 0 < M ∧ ShortAt.{v} α γ (α*γ) q M := by
  have qp := q_pos ha hj
  let C := (constant α γ q).toReal
  have cp : 0 ≤ C := ENNReal.toReal_nonneg
  refine ⟨C^q + 1,by positivity,?_⟩
  intro Ω m P _ F _ _ d μ X u B sol R D δ y hd hu hl hD a
  have hds : 1+(δ.toNNReal:ℝ) ≤ D := by rw [Real.coe_toNNReal _ hd.le]; linarith
  have hdu : δ.toNNReal ≤ 1 := by
    exact_mod_cast (show (δ.toNNReal:ℝ) ≤ (↑(1:ℝ≥0):ℝ) by simpa [Real.coe_toNNReal _ hd.le] using hu)
  obtain ⟨hf,_,bound⟩ := short_backward_heat (b:=B) sol
    (Real.toNNReal_pos.mpr hd) hdu hds hD y hj hq
  have data : Paths.WeakData P F α μ X u := by
    cases d with
    | white W =>
      change SHEClosed.Actual.Tight.Series.WhitePath W B.scheme γ μ X u at sol
      exact sol.data
    | marked J =>
      change SHEClosed.Actual.Tight.Series.MarkedPath J B.scheme γ μ X u at sol
      exact sol.data
  let U := fun z => (shiftedPeak X R δ.toNNReal D y z)^q
  let K := constant α γ q * (δ.toNNReal:ℝ≥0∞)^((1-α*γ/2)/α)
  have hK : K^q ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg qp.le
    exact ENNReal.mul_ne_top hf (ENNReal.rpow_ne_top_of_nonneg
      (div_nonneg (by linarith [ha.upper]) (zero_lt_one.trans ha.lower).le) ENNReal.coe_ne_top)
  have cond : ∀ᵐ z ∂P, (P⁻[U | F R]) z ≤ K^q := by
    filter_upwards [bound R] with z h
    have p := ENNReal.rpow_le_rpow h qp.le
    rwa [← ENNReal.rpow_mul,one_div_mul_cancel qp.ne',ENNReal.rpow_one] at p
  have i : ∫⁻ z, U z ∂P ≠ ∞ := by
    rw [← lintegral_condLExp (F.le R) P U]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hK (measure_ne_top P univ)) ?_
    rw [← lintegral_const]
    exact lintegral_mono_ae cond
  have hm : AEMeasurable U P := (shifted_ae data hds R y).pow_const q
  let W := fun z => (U z).toReal
  have iw : Integrable W P := integrable_toReal_of_lintegral_ne_top hm i
  have pos : 0 ≤ᵐ[P] W := ae_of_all P fun z => ENNReal.toReal_nonneg
  have e : (fun w => ENNReal.ofReal (P[W | F R] w)) =ᵐ[P] condLExp (F R) P U := by
    apply ae_eq_condLExp (F.le R) P _ stronglyMeasurable_condExp.measurable.ennreal_ofReal
    intro S hS
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae (condExp_nonneg (m:=F R) pos)),
      setIntegral_condExp (F.le R) iw hS,
      ofReal_integral_eq_lintegral_ofReal iw.integrableOn (ae_restrict_of_ae pos)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (ae_lt_top' hm i)] with z h
    exact ENNReal.ofReal_toReal h.ne
  refine ⟨W,iw,?_⟩
  filter_upwards [e,cond,ae_lt_top' hm i] with z he hb hfin
  refine ⟨ENNReal.toReal_nonneg,?_,?_⟩
  · have p := (ENNReal.ofReal_le_iff_le_toReal hK).mp (he.le.trans hb)
    unfold K at p
    rw [← ENNReal.toReal_rpow,ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.coe_toReal,
      Real.coe_toNNReal _ hd.le, Real.mul_rpow ENNReal.toReal_nonneg (by positivity),
      ← Real.rpow_mul hd.le,show (1-α*γ/2)/α*q = c₀ α (α*γ) q by unfold c₀; ring] at p
    exact p.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  intro v hv
  have hpt : ‖HeatStart.evolve (X (R+v.toNNReal) z) (D-v) y - a z‖ₑ /
      (1+ ENNReal.ofReal (a z)) ≤ shiftedPeak X R δ.toNNReal D y z := by
    unfold shiftedPeak normedPeak ShortV8.oscillation
    apply ENNReal.div_le_div_right
    refine le_iSup₂_of_le v.toNNReal (Real.toNNReal_mono hv.2) ?_
    rw [Real.coe_toNNReal _ hv.1]
  have p := ENNReal.toReal_mono hfin.ne (ENNReal.rpow_le_rpow hpt qp.le)
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_div,
    ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (show 0 ≤ a z from HeatStart.nonneg _ _ _),
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at p
  exact p

end Unified.DotTakeover.Zoom
