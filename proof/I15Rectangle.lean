import Unified.DotTakeover.Zoom.Consumer

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local16 Unified.Local16.ShortV8
open Unified.Local16.Strong (Fixed)
open scoped NNReal ENNReal
namespace Unified.DotTakeover.Zoom
universe v w
set_option maxHeartbeats 2200000

theorem short_rectangle {α γ q : ℝ} (ha : RootAux.Admissible α γ)
    (hj : α*γ < q) (hq : q < α) :
    RectangleScreen.Short.{v} α γ (α*γ) q := by
  have qp := q_pos ha hj
  refine ⟨(constant α γ q).toReal + 1,by positivity,?_⟩
  intro Ω m P ip F rc fc X u d ξ hξ A ho hbnd hf μ sol D δ y hd hu hl hD a
  let B : Fixed α := ⟨ξ,hξ,A,ho,hbnd,hf⟩
  have hds : 1+(δ.toNNReal:ℝ) ≤ D := by rw [Real.coe_toNNReal _ hd.le]; linarith
  have hdu : δ.toNNReal ≤ 1 := by
    exact_mod_cast (show (δ.toNNReal:ℝ) ≤ (↑(1:ℝ≥0):ℝ) by simpa [Real.coe_toNNReal _ hd.le] using hu)
  obtain ⟨fin,bound,_⟩ := short_backward_heat (b:=B) sol
    (Real.toNNReal_pos.mpr hd) hdu hds hD y hj hq
  have data : Paths.WeakData P F α μ X u := by
    cases d with
    | white W =>
      change SHEClosed.Actual.Tight.Series.WhitePath W B.scheme γ μ X u at sol
      exact sol.data
    | marked J =>
      change SHEClosed.Actual.Tight.Series.MarkedPath J B.scheme γ μ X u at sol
      exact sol.data
  let U := fun w => normedPeak δ.toNNReal D y μ (fun s => X s w)
  have hm : AEMeasurable U P := start_ae data hds y
  have hk := ENNReal.mul_ne_top fin (ENNReal.rpow_ne_top_of_nonneg
    (show 0 ≤ (1-α*γ/2)/α from div_nonneg (by linarith [ha.upper]) (zero_lt_one.trans ha.lower).le)
    (ENNReal.coe_ne_top (r:=δ.toNNReal)))
  have hi : ∫⁻ w, U w ^ q ∂P ≠ ∞ := by
    intro e
    have p : (∫⁻ w, U w ^ q ∂P)^(1/q) ≠ ∞ := ne_top_of_le_ne_top hk bound
    exact p (by rw [e,ENNReal.top_rpow_of_pos (by positivity : 0 < 1/q)])
  have eq : (fun w => |(U w).toReal|^q) = fun w => ((U w)^q).toReal := by
    funext w
    rw [abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.toReal_rpow]
  refine ⟨fun w => (U w).toReal,?_,?_,?_⟩
  · rw [eq]
    exact integrable_toReal_of_lintegral_ne_top (hm.pow_const q) hi
  · rw [eq,integral_toReal (hm.pow_const q) (ae_lt_top' (hm.pow_const q) hi)]
    have h := ENNReal.toReal_mono hk bound
    rw [← ENNReal.toReal_rpow,ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.coe_toReal,Real.coe_toNNReal _ hd.le] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  intro s hs
  filter_upwards [(peak_finite hm qp hi).1] with z hz
  have hpt : ‖HeatStart.evolve (X s.toNNReal z) (D-s) y - HeatStart.evolve μ D y‖ₑ /
      (1+ ENNReal.ofReal (HeatStart.evolve μ D y)) ≤ U z := by
    unfold U normedPeak ShortV8.oscillation
    apply ENNReal.div_le_div_right
    refine le_iSup₂_of_le s.toNNReal (Real.toNNReal_mono hs.2) ?_
    rw [Real.coe_toNNReal _ hs.1]
  have h := ENNReal.toReal_mono hz hpt
  rw [ENNReal.toReal_div,ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_one,ENNReal.toReal_ofReal (HeatStart.nonneg _ _ _),
    Real.eNorm_eq_ofReal_abs,ENNReal.toReal_ofReal (abs_nonneg _)] at h
  exact h
#print axioms short_rectangle
end Unified.DotTakeover.Zoom
