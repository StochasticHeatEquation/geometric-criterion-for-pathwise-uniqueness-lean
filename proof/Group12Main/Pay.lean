import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace SHEUnified.Group12.Slice

variable {t A B ε d : ℝ}
theorem choose_cutoff (ha : 0 < A) (_hb : 0 < B) (he : 0 < ε) :
    ∃ t d : ℝ, 1 ≤ t ∧ 0 < d ∧ 2*A/t*B ≤ ε ∧ 2*A*t*d ≤ ε := by
  let t := max 1 (2*A*B/ε)
  have ht : 1 ≤ t := le_max_left _ _
  have pt := zero_lt_one.trans_le ht
  refine ⟨t,ε/(2*A*t),ht,by positivity,?_,by rw [mul_div_cancel₀ _ (by positivity)]⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ pt,mul_comm ε]
  exact (div_le_iff₀ he).mp (le_max_right _ _)

theorem large_or_bad (ha : 0 < A) (pt : 0 < t) {x u v : ℝ} (hx : 0 ≤ x)
    (hu : |u| ≤ A*Real.sqrt x) (hv : |v| ≤ A*t) :
    (t^2 < x → |u-v| ≤ 2*A/t*x) ∧ (x ≤ t^2 → |u-v| ≤ 2*A*t) := by
  have b := (abs_sub u v).trans (add_le_add hu hv)
  constructor
  · intro h
    have s := Real.sqrt_nonneg x
    have q := Real.sq_sqrt hx
    have g : t ≤ Real.sqrt x := by nlinarith
    refine b.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ pt]
    calc
      _ = A*(Real.sqrt x*t + t*t) := by ring
      _ ≤ A*(2*x) := mul_le_mul_of_nonneg_left (by nlinarith) ha.le
      _ = _ := by ring
  intro h
  have g := Real.sqrt_le_iff.mpr ⟨pt.le,h⟩
  exact b.trans (by linarith [mul_le_mul_of_nonneg_left g ha.le])

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure E}

theorem pay (ha : 0 < A) (pt : 0 < t) (he : 0 < ε) (pd : 0 < d)
    (low : 2*A/t*B ≤ ε) (high : 2*A*t*d ≤ ε)
    {Y : Ω → E} (my : Measurable Y) (law : P.map Y = Q)
    {w F H : E → ℝ} (mw : Measurable w) (iw : Integrable w Q)
    (cost : (∫ u, w u ∂Q) ≤ B) (nn : ∀ x, 0 ≤ w x) (mF : Measurable F)
    (iF : Integrable F Q) (mH : Measurable H) (iH : Integrable H Q)
    (u : ∀ x, |F x| ≤ A*Real.sqrt (w x)) (v : ∀ x, |H x| ≤ A*t)
    {bad : Set Ω} (err : P bad ≤ ENNReal.ofReal d)
    (good : ∀ᵐ ω ∂P, ω ∉ bad → w (Y ω) ≤ t^2 → |F (Y ω)-H (Y ω)| ≤ ε) :
    |(∫ x, F x ∂Q) - ∫ x, H x ∂Q| ≤ 3*ε := by
  let S := toMeasurable P bad
  have m := measurableSet_toMeasurable P bad
  have small : P.real S ≤ d := by
    rw [Measure.real, show P S = P bad from measure_toMeasurable _]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top err).trans_eq (ENNReal.toReal_ofReal pd.le)
  subst Q
  rw [integral_map my.aemeasurable mw.aestronglyMeasurable] at cost
  rw [integrable_map_measure mw.aestronglyMeasurable my.aemeasurable] at iw
  rw [integrable_map_measure mF.aestronglyMeasurable my.aemeasurable] at iF
  rw [integrable_map_measure mH.aestronglyMeasurable my.aemeasurable] at iH
  simp only [Function.comp_def] at iw iF iH
  rw [integral_map my.aemeasurable mF.aestronglyMeasurable,
      integral_map my.aemeasurable mH.aestronglyMeasurable,← integral_sub iF iH]
  let Z := S.indicator (fun _ => 2*A*t)
  have iz : Integrable Z P := (integrable_const _).indicator m
  have ic := iw.const_mul (2*A/t)
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae (iF.sub iH).abs (((integrable_const ε).add ic).add iz) ?_).trans ?_)
  · filter_upwards [good] with ω h
    change |F (Y ω) - H (Y ω)| ≤ ε + 2*A/t*w (Y ω) + Z ω
    have p := nn (Y ω)
    have pz : 0 ≤ Z ω := Set.indicator_nonneg (fun _ _ => by positivity) _
    have a := large_or_bad ha pt p (u (Y ω)) (v (Y ω))
    rcases lt_or_ge (t^2) (w (Y ω)) with l|l
    · linarith [a.1 l]
    have h' : 0 ≤ 2*A/t*w (Y ω) := by positivity
    by_cases b : ω ∈ S
    · rw [show Z ω = 2*A*t from indicator_of_mem b _]
      linarith [a.2 l]
    linarith [h (fun k => b (subset_toMeasurable P bad k)) l]
  simp only [Pi.add_apply]
  rw [integral_add ((integrable_const ε).fun_add ic) iz,integral_add (integrable_const ε) ic,
      integral_const,probReal_univ,one_smul,integral_const_mul]
  have v' : (∫ ω, Z ω ∂P) ≤ ε := by
    unfold Z
    rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left small (by positivity : 0 ≤ 2*A*t)).trans high
  linarith [(mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ 2*A/t)).trans low]


end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.choose_cutoff
#print axioms SHEUnified.Group12.Slice.choose_cutoff
#check SHEUnified.Group12.Slice.large_or_bad
#print axioms SHEUnified.Group12.Slice.large_or_bad
#check SHEUnified.Group12.Slice.pay
#print axioms SHEUnified.Group12.Slice.pay
