import DotBias6.Truncated
import DotBias6.Budget
import Unified.Local16.Passage
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The only entropy input is the upper-truncated terminal log. The
overshoot input is exactly the eligible-level assertion from mass-change. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} {Z : ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {θ ζ : Ω → WithTop ℝ≥0} {l K α G : ℝ}

theorem exp_tail_mean {U : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hu : Measurable U) (hn : ∀ ω, 0 ≤ U ω)
    (ht : ∀ w : ℝ, 0 < w → Q {ω | w < U ω} ≤ ENNReal.ofReal (exp (-p * w))) :
    Integrable U Q ∧ (∫ ω, U ω ∂Q) ≤ 1 / p := by
  have hn' : ∀ᵐ ω ∂Q, 0 ≤ U ω := ae_of_all _ hn
  have h : (∫⁻ ω, ENNReal.ofReal (U ω) ∂Q) ≤ ENNReal.ofReal (1 / p) := by
    rw [lintegral_eq_lintegral_meas_lt Q hn' hu.aemeasurable]
    have he : (∫ w in Ioi (0 : ℝ), exp (-p * w)) = 1 / p := by
      rw [integral_exp_mul_Ioi (neg_neg_of_pos hp)]
      simp
    rw [← he,ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0) (ae_of_all _ fun _ => (exp_pos _).le)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact ht w hw
  have hi : Integrable U Q := by
    refine ⟨hu.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs,abs_of_nonneg (hn _)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn'] at h
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h⟩

def Eligible (Q : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (α l : ℝ) : Prop :=
  ∀ w : ℝ, 0 ≤ w →
    Q (firstOvershoot Z T l w) ≤ ENNReal.ofReal (exp (-(α-1)*w)) * Q (logHit Z T l)

theorem excess_bound [IsProbabilityMeasure Q] (ha : 1 < α)
    (hlevel : Eligible Q Z T α l)
    (hpre : ∀ᵐ ω ∂Q, ∀ t < (θ ω).untopA, log (Z t ω) < l)
    (hθ : ∀ ω, θ ω ≤ (T : WithTop ℝ≥0)) (hz : ζ ≤ θ)
    (hm : Measurable (stoppedValue Z ζ)) :
    let U := fun ω => max (log (stoppedValue Z ζ ω) - l) 0
    Integrable U Q ∧ (∫ ω, U ω ∂Q) ≤ 1 / (α-1) := by
  intro U
  refine exp_tail_mean (sub_pos.mpr ha) ((hm.log.sub measurable_const).max measurable_const)
    (fun _ => le_max_right ..) ?_
  intro w hw
  refine le_trans ?_ ((hlevel w hw.le).trans (mul_le_of_le_one_right' (prob_le_one)))
  apply measure_mono_ae
  filter_upwards [hpre] with ω h hω
  have hle := WithTop.untopA_mono (WithTop.coe_lt_top T).ne ((hz ω).trans (hθ ω))
  have hle' := WithTop.untopA_mono ((hθ ω).trans_lt (WithTop.coe_lt_top T)).ne (hz ω)
  have he : w < log (stoppedValue Z ζ ω) - l :=
    (lt_max_iff.mp hω).resolve_right hw.not_gt
  refine ⟨(ζ ω).untopA, hle,fun t ht => h _ (ht.trans_le hle'),?_⟩
  change l + w < log (stoppedValue Z ζ ω)
  linarith

variable [IsProbabilityMeasure P] [F.IsComplete P]

theorem uniform_stopped_log_entropy
    (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1)
    (ha : 1 < α) (hl : 1 < l) (hlK : l < K-1)
    (hG : (∫ ω, min K (log (Z T ω)) ∂law P Z T) < G)
    (hlevel : Eligible (law P Z T) Z T α l)
    (hpre : ∀ᵐ ω ∂law P Z T, ∀ t < (θ ω).untopA, log (Z t ω) < l)
    (hθ : ∀ ω, θ ω ≤ (T : WithTop ℝ≥0)) :
    let Q := law P Z T
    EntropyThrough Q F Z θ (G + 1 / (α-1)) ∧
    ∀ ζ, IsStoppingTime F ζ → ζ ≤ θ →
      Integrable (fun ω => negLog (stoppedValue Z ζ ω)) Q ∧
      (∫ ω, negLog (stoppedValue Z ζ ω) ∂Q) ≤ 1 / exp 1 := by
  intro Q
  letI : IsProbabilityMeasure Q := probability hm hn h0 T
  refine ⟨?_,fun ζ hs hz => stopped_negative hm hn hc hs (fun ω => (hz ω).trans (hθ ω))⟩
  intro ζ hs hz
  have ht (ω) := (hz ω).trans (hθ ω)
  have hlt := (zero_lt_one.trans hl).le
  have hme := (stop_meas hm hc hs ht).mono hs.measurableSpace_le le_rfl
  have htr := trunc_int hm hn hc h0 hs ht hlt
  have hmean := trunc_at_stop hm hn hc h0 hs ht hlt (by linarith : l + 1 ≤ K)
  have hex := excess_bound ha hlevel hpre hθ hz hme
  let X := fun ω => min l (log (stoppedValue Z ζ ω))
  let U := fun ω => max (log (stoppedValue Z ζ ω) - l) 0
  have e : (fun ω => log (stoppedValue Z ζ ω)) = X + U := by
    funext ω
    simp only [Pi.add_apply,X,U]
    rcases le_total l (log (stoppedValue Z ζ ω)) with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),add_zero]
  rw [e]
  refine ⟨htr.add hex.1,?_⟩
  change (∫ ω, min l (log (stoppedValue Z ζ ω)) + max (log (stoppedValue Z ζ ω) - l) 0
    ∂law P Z T) ≤ _
  rw [integral_add htr hex.1]
  exact add_le_add (hmean.trans hG.le) hex.2

#check @uniform_stopped_log_entropy
#print axioms exp_tail_mean
#print axioms excess_bound
#print axioms uniform_stopped_log_entropy
end DotBias6
