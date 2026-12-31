import ShortB106V8
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/- Real Lq form of the two estimates. The finite moment is proved before
   passing from the extended nonnegative supremum to its real value. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
open G23.JointLaw (path path_agrees path_meas)
namespace Unified.Local16.ShortV8
open ClockRoot Strong HeatStart

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a γ q D x : ℝ} {δ r : ℝ≥0}
    {μ : State} {X : Paths.Process Ω} {u : Paths.Field Ω}

def shiftedPeak (X : Paths.Process Ω) (r δ : ℝ≥0) (D x : ℝ) (w : Ω) : ℝ≥0∞ :=
  normedPeak δ D x (X r w) (fun t => X (r+t) w)

omit [IsProbabilityMeasure P] in
theorem shifted_ae [F.IsComplete P] (h : Paths.WeakData P F a μ X u)
    (hD : 1+(δ:ℝ) ≤ D) (r : ℝ≥0) (x : ℝ) :
    AEMeasurable (shiftedPeak X r δ D x) P := by
  have hx := (h.adapted r).mono (F.le r) le_rfl
  let Y : Ω → Clock.Trajectory := fun w => (Strong.tail r (path μ X w)).val
  have hy (s : ℝ≥0) : Measurable (fun w => Y w s) :=
    (measurable_pi_apply (r+s)).comp (measurable_subtypeVal.comp (path_meas h))
  have ho := oscillation_meas (Y:=Y) (δ:=δ) (D:=D) hx hy
    (fun w => (Strong.tail r (path μ X w)).property) (by linarith) x
  have hb : Measurable (fun w => evolve (X r w) D x) :=
    Absorption.joint_heat.comp (f:=fun w => (X r w,D,x)) (hx.prodMk measurable_const)
  have hratio : Measurable (fun w => normedPeak δ D x (X r w) (Y w)) :=
    ho.div (measurable_const.add hb.ennreal_ofReal)
  refine hratio.aemeasurable.congr ?_
  filter_upwards [path_agrees h] with w hw
  have eq : Y w = fun t => X (r+t) w := funext fun t => hw (r+t)
  exact congrArg (normedPeak δ D x (X r w)) eq

omit [IsProbabilityMeasure P] in
theorem start_ae [F.IsComplete P] (h : Paths.WeakData P F a μ X u)
    (hD : 1+(δ:ℝ) ≤ D) (x : ℝ) :
    AEMeasurable (fun w => normedPeak δ D x μ (fun s => X s w)) P := by
  refine (shifted_ae h hD 0 x).congr ?_
  filter_upwards [h.initial] with w hw
  simp only [shiftedPeak,hw,zero_add]

omit [IsProbabilityMeasure P] in
theorem peak_finite {U : Ω → ℝ≥0∞} (hu : AEMeasurable U P) (hq : 0 < q)
    (hi : ∫⁻ w, U w ^ q ∂P ≠ ∞) :
    (∀ᵐ w ∂P, U w ≠ ∞) ∧ (fun w => ‖(U w).toReal‖ₑ ^ q) =ᵐ[P] fun w => U w ^ q := by
  have he : ∀ᵐ w ∂P, U w ≠ ∞ := by
    filter_upwards [ae_lt_top' (hu.pow_const q) hi] with w hw h
    rw [h,ENNReal.top_rpow_of_pos hq] at hw
    exact (lt_irrefl _ hw)
  refine ⟨he,?_⟩
  filter_upwards [he] with w hw
  rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hw]

theorem conditional_finite {U : Ω → ℝ≥0∞} {K : ℝ≥0∞} (hu : AEMeasurable U P)
    (hq : 0 < q) (hk : K ≠ ∞)
    (he : ∀ᵐ w ∂P, (P⁻[(fun z => U z ^ q) | F r] w)^(1/q) ≤ K) :
    (∀ᵐ w ∂P, U w ≠ ∞) ∧
    ∀ᵐ w ∂P, (P⁻[(fun z => ‖(U z).toReal‖ₑ ^ q) | F r] w)^(1/q) ≤ K := by
  have hi : ∫⁻ w, U w ^ q ∂P ≠ ∞ := by
    rw [← lintegral_condLExp (F.le r) P (fun w => U w ^ q)]
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le hk) (measure_ne_top P univ)) ?_
    rw [← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [he] with w hw
    have h := ENNReal.rpow_le_rpow hw hq.le
    rwa [← ENNReal.rpow_mul,one_div_mul_cancel hq.ne',ENNReal.rpow_one] at h
  obtain ⟨ha,hm⟩ := peak_finite hu hq hi
  refine ⟨ha,?_⟩
  filter_upwards [condLExp_congr_ae (mΩ:=F r) hm,he] with w hw h
  rwa [hw]

variable [F.IsComplete P] [F.IsRightContinuous]
theorem short_backward_heat_original {L : Driver P F a}
    {ξ : ℝ} (hξ : 0 < ξ) {A : Set ℝ} (hA : OrdConnected A)
    (hb : a < 2 → Bornology.IsBounded A) (hf : a = 2 → A = univ)
    (h : SchemePath L (.regularized ξ hξ A hA hb hf) γ μ X u)
    (hδ : 0 < δ) (hu : δ ≤ 1)
    (hD : ∀ s : ℝ≥0, s ≤ δ → 1 ≤ D-s ∧ D-s ≤ 128)
    (x : ℝ) (hj : a*γ < q) (hqa : q < a) :
    constant a γ q ≠ ∞ ∧
    (∀ᵐ w ∂P, normedPeak δ D x μ (fun s => X s w) ≠ ∞) ∧
    eLpNorm (fun w => (normedPeak δ D x μ (fun s => X s w)).toReal)
        (ENNReal.ofReal q) P ≤ constant a γ q * (δ:ℝ≥0∞)^((1-a*γ/2)/a) ∧
    ∀ r : ℝ≥0, (∀ᵐ w ∂P, shiftedPeak X r δ D x w ≠ ∞) ∧
      ∀ᵐ w ∂P, (P⁻[(fun z => ‖(shiftedPeak X r δ D x z).toReal‖ₑ ^ q) | F r] w)^(1/q) ≤
        constant a γ q * (δ:ℝ≥0∞)^((1-a*γ/2)/a) := by
  let b : Fixed a := ⟨ξ,hξ,A,hA,hb,hf⟩
  have h₁ : 1+(δ:ℝ) ≤ D := by linarith [(hD δ le_rfl).1]
  have h₂ : D ≤ 128 := by simpa only [NNReal.coe_zero,sub_zero] using (hD 0 bot_le).2
  have hd : Paths.WeakData P F a μ X u := by
    cases L with
    | white W =>
      change SHEClosed.Actual.Tight.Series.WhitePath W _ γ μ X u at h
      exact h.data
    | marked J =>
      change SHEClosed.Actual.Tight.Series.MarkedPath J _ γ μ X u at h
      exact h.data
  have had := ShortInput05.path_range h
  have hq := q_pos had hj
  have hm := start_ae hd h₁ x
  obtain ⟨hk,he,hc⟩ := short_backward_heat (b:=b) h hδ hu h₁ h₂ x hj hqa
  obtain ⟨hfin,hreal⟩ := peak_finite hm hq
    (ne_top_of_le_ne_top (bound_finite had hj δ) (deterministic_moment h hδ hu h₁ h₂ x hj hqa))
  refine ⟨hk,hfin,?_,?_⟩
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top hm.ennreal_toReal.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq.le,lintegral_congr_ae hreal]
    exact he
  · intro r
    have ht : 0 ≤ (1-a*γ/2)/a := by
      have hle : a*γ ≤ 2 := by rw [mul_comm]; exact had.high
      exact div_nonneg (by linarith) (zero_lt_one.trans had.lower).le
    exact conditional_finite (F:=F) (r:=r) (shifted_ae hd h₁ r x) hq
      (ENNReal.mul_ne_top hk (ENNReal.rpow_ne_top_of_nonneg ht ENNReal.coe_ne_top)) (hc r)
end Unified.Local16.ShortV8
