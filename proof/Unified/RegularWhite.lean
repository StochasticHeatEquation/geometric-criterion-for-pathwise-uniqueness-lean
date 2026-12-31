import Unified.RegularWhiteLinear
import Unified.RegularJump

/-! Localized scalar moments at exponent 2/γ for the normalized Gaussian driver. -/
open MeasureTheory SheTheorem Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Gaussian Mild Shift

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ : ℝ} {g : Test} {ξ : Ω → FiniteMeasure ℝ}
    {X : Paths.Process Ω} {τ : Ω → WithTop ℝ≥0}

def whiteConstant (q : ℝ) (K : ℝ≥0∞) :=
  ENNReal.ofReal (Tail.gaussConst q) * K ^ (q/2-1)

theorem whiteConstant_finite {q : ℝ} (hq : 2 ≤ q) {K : ℝ≥0∞} (hK : K < ∞) :
    whiteConstant q K < ∞ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by linarith : 0 ≤ q/2-1) hK.ne)

theorem white_estimate (h : WhiteEvolution W γ ξ X u) (hg : Good g)
    (hH : PredictableField F (integrand γ u g))
    (hL : LocallySquareIntegrable P (integrand γ u g))
    (T : ℝ≥0) (hτ : IsStoppingTime F τ)
    {q c : ℝ} (hq : q = 2/γ) (_hc : 0 < c) {K : ℝ≥0∞} (hK : K < ∞)
    (hk : (∫⁻ p, ENNReal.ofReal |g (p.1.toNNReal,p.2)/c| ^ (2:ℝ) ∂Clock.spaceTime T) ≤ K) :
    (∫⁻ ω in {ω | (T : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal |Real.sqrt 2 * localIntegral W hH hL T ω / c| ^ q ∂P) ≤
      whiteConstant q K * (1 + ∫⁻ p, ENNReal.ofReal |g (p.1.toNNReal,p.2) / c| ^ (2:ℝ) *
        moment P τ u 2 p ∂Clock.spaceTime T) := by
  let w := white_input h
  have hγ : 0 < γ := lt_of_lt_of_le (by norm_num) h.admissible.1
  have hq' : 1 ≤ q := by rw [hq,le_div_iff₀ hγ]; linarith [h.admissible.2]
  have hd := good_quotient hg c
  have hp := predictable_integrand w.predictable γ hd.1
  have hl := w.testLocal hd
  have hm := white_moment W (hp.stopField hτ) (white_stop_local hl τ) T hq'
  have hb := white_clock_bound (P := P) w.predictable hτ hd.1 hγ h.admissible.2 hq T hK hk
  have he := hm.trans (mul_le_mul_right hb _)
  rw [← mul_assoc] at he
  refine le_trans ?_ (he.trans (mul_le_mul_right le_add_self _))
  refine le_trans ?_ (lintegral_mono' (μ := P.restrict {ω | (T : WithTop ℝ≥0) ≤ τ ω}) Measure.restrict_le_self le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (F.le _ _ (hτ.measurableSet_ge T)),
    ae_restrict_of_ae (white_stop W hp hl T hτ),
    ae_restrict_of_ae (white_div w hg c T)] with ω ht hs hv
  simp only [WhiteInput.noise,dite_eq_left hg,dite_eq_left hd] at hv
  rw [← hv,hs ht]

open HeatStart MildKernel

theorem white_smoothed_sub (h : WhiteEvolution W γ ξ X u)
    (T : ℝ≥0) {r : ℝ} (hr : (T:ℝ) < r) (x y : ℝ) :
    let g := onTime T (MildKernel.φ r x) - onTime T (MildKernel.φ r y)
    ∃ (hH : PredictableField F (integrand γ u g))
      (hL : LocallySquareIntegrable P (integrand γ u g)),
      ∀ᵐ ω ∂P, evolve (X T ω) (r - T) x - evolve (X T ω) (r - T) y =
        evolve (ξ ω) r x - evolve (ξ ω) r y + Real.sqrt 2 * localIntegral W hH hL T ω := by
  let w := white_input h
  have hx := good_onTime hr x
  have hy := good_onTime hr y
  have hg := jump_good_sub hx hy
  obtain ⟨_,_,he⟩ := h.smoothed T hr x
  obtain ⟨_,_,hf⟩ := h.smoothed T hr y
  refine ⟨predictable_integrand w.predictable γ hg.1,w.testLocal hg,?_⟩
  have ha := w.noise_add hg hy T
  rw [sub_add_cancel] at ha
  filter_upwards [he,hf,ha] with ω h1 h2 h3
  simp only [Pi.add_apply,WhiteInput.noise,dite_eq_left hx,dite_eq_left hy,dite_eq_left hg] at h3
  rw [h1,h2,h3]
  ring

theorem white_smoothed_estimate (h : WhiteEvolution W γ ξ X u)
    (T : ℝ≥0) {r : ℝ} (hr : (T:ℝ) < r) (x : ℝ) (hτ : IsStoppingTime F τ)
    {q c : ℝ} (hq : q = 2/γ) (hc : 0 < c) {K : ℝ≥0∞} (hK : K < ∞)
    (hk : (∫⁻ p,
        ENNReal.ofReal |onTime T (MildKernel.φ r x) (p.1.toNNReal,p.2) / c| ^ (2:ℝ) ∂Clock.spaceTime T) ≤ K) :
    (∫⁻ ω in {ω | (T : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal |(evolve (X T ω) (r - T) x - evolve (ξ ω) r x) / c| ^ q ∂P) ≤
      whiteConstant q K * (1 + ∫⁻ p,
        ENNReal.ofReal |onTime T (MildKernel.φ r x) (p.1.toNNReal,p.2) / c| ^ (2:ℝ) *
        moment P τ u 2 p ∂Clock.spaceTime T) := by
  obtain ⟨hH,hL,he⟩ := h.smoothed T hr x
  refine le_trans (le_of_eq (lintegral_congr_ae ?_))
    (white_estimate h (good_onTime hr x) hH hL T hτ hq hc hK hk)
  filter_upwards [ae_restrict_of_ae he] with ω hw
  rw [hw,add_sub_cancel_left]

theorem white_smoothed_sub_estimate (h : WhiteEvolution W γ ξ X u)
    (T : ℝ≥0) {r : ℝ} (hr : (T:ℝ) < r) (x y : ℝ) (hτ : IsStoppingTime F τ)
    {q c : ℝ} (hq : q = 2/γ) (hc : 0 < c) {K : ℝ≥0∞} (hK : K < ∞)
    (hk : (∫⁻ p,
        ENNReal.ofReal |(onTime T (MildKernel.φ r x) - onTime T (MildKernel.φ r y))
          (p.1.toNNReal,p.2) / c| ^ (2:ℝ) ∂Clock.spaceTime T) ≤ K) :
    (∫⁻ ω in {ω | (T : WithTop ℝ≥0) ≤ τ ω},
      ENNReal.ofReal |((evolve (X T ω) (r - T) x - evolve (X T ω) (r - T) y) -
        (evolve (ξ ω) r x - evolve (ξ ω) r y)) / c| ^ q ∂P) ≤
      whiteConstant q K * (1 + ∫⁻ p,
        ENNReal.ofReal |(onTime T (MildKernel.φ r x) - onTime T (MildKernel.φ r y))
          (p.1.toNNReal,p.2) / c| ^ (2:ℝ) *
        moment P τ u 2 p ∂Clock.spaceTime T) := by
  obtain ⟨hH,hL,he⟩ := white_smoothed_sub h T hr x y
  have hg := jump_good_sub (good_onTime hr x) (good_onTime hr y)
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (white_estimate h hg hH hL T hτ hq hc hK hk)
  filter_upwards [ae_restrict_of_ae he] with ω hw
  rw [hw,add_sub_cancel_left]

end Unified.Regular
#print axioms Unified.Regular.white_estimate
#print axioms Unified.Regular.white_smoothed_sub
#print axioms Unified.Regular.white_smoothed_estimate
#print axioms Unified.Regular.white_smoothed_sub_estimate
