import Unified.Local16.SharpRate
import Unified.Local16.TailTransfer

/-! Exponential bound with the exact log jump-square rate, before
taking a small-parameter limit. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {s t T : ℝ≥0} {B : Set Ω}
  {M : ℝ≥0 → Ω → ℝ} {d q : ℝ} {a : Index} {R : Ω → ℝ≥0 → ℝ → ℝ}

def damped (a : Index) (η X K : ℝ) := η * X + η^2/2*c₂ a * K

theorem damped_path (hq : 0 < q) (hq' : q < 1) (hf : Measurable (fracCost a q R))
    (hst : s ≤ t) {ω : Ω} (ht : amplitudeClock a R 0 t ω < ∞)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) :
    let K := fun r => (amplitudeClock a R 0 r ω).toReal
    let X := (log (y/d) - c₁ a * K t) - (log (x/d) - c₁ a * K s)
    ENNReal.ofReal y * ENNReal.ofReal (exp (-damped a (1-q) X (K t - K s))) ≤
      ENNReal.ofReal (y^q) * backSum (fracCost a q R) s t ω * ENNReal.ofReal (x^(1-q)) := by
  intro K X
  have hm : amplitudeClock a R 0 s ω ≤ amplitudeClock a R 0 t ω :=
    lintegral_mono_set (Ioc_subset_Ioc_right hst)
  have hu : 0 ≤ K t - K s := sub_nonneg.mpr (ENNReal.toReal_mono ht.ne hm)
  have h : y * exp (-damped a (1-q) X (K t-K s)) ≤
      y^q * exp (fracRate a q * (K t-K s)) * x^(1-q) := by
    have h₁ := mul_le_mul_of_nonneg_right (sharp_rate a hq hq') hu
    unfold X damped
    rw [log_div hx.ne' hd.ne',log_div hy.ne' hd.ne',Real.rpow_def_of_pos hy,
      Real.rpow_def_of_pos hx,← exp_add,← exp_add]
    nth_rw 1 [← exp_log hy]
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul hy.le,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (Real.rpow_nonneg hy.le _)] at he
  exact he.trans (mul_le_mul_left (mul_le_mul_right (back_clock hq hq' hf hst ht) _) _)

theorem mass_back (hq : 0 < q) (hm : Adapted F M) (hn : ∀ᵐ ω ∂P, ∀ r, 0 ≤ M r ω)
    (hf : Measurable[F.predictable] (fracCost a q R))
    (hdis : Dissipates F P (powerMass M q) (fracCost a q R))
    (hst : s ≤ t) (hb : MeasurableSet[F s] B) :
    (∫⁻ ω in B, powerMass M q t ω * backSum (fracCost a q R) s t ω *
      powerMass M (1-q) s ω ∂P) ≤ ∫⁻ ω in B, ENNReal.ofReal (M s ω) ∂P := by
  have hw (r) : Measurable (powerMass M q r) :=
    (((hm r).mono (F.le r) le_rfl).pow_const q).ennreal_ofReal
  have hg : Measurable[F s] (powerMass M (1-q) s) := ((hm s).pow_const _).ennreal_ofReal
  refine (back_weight hw hf hdis hst hb hg).trans_eq (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae hn] with ω h
  unfold powerMass
  rcases (h s).eq_or_lt with hx|hx
  · rw [← hx,Real.zero_rpow hq.ne',ENNReal.ofReal_zero,zero_mul]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),← Real.rpow_add hx,
    add_sub_cancel,Real.rpow_one]

end Unified.Local16
