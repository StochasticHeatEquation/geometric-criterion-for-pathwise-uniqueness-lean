import Unified.Local18.Absorbing
import Unified.HolderChainGrid

/-!
Only increment moments are needed from the terminal law. The initial
mass is divided out before chaining. The same ζ and the same finite
coefficient then work for every start, with no point-value moment at 0.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Unified.Shift Unified.Shift.Endpoint
open Unified.Regular.Chain
open scoped NNReal ENNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

def massScale (μ : FM) : ℝ := 1 + (μ : Measure ℝ).real univ

theorem scale_pos (μ : FM) : 0 < massScale μ :=
  add_pos_of_pos_of_nonneg zero_lt_one measureReal_nonneg

def diffAt (η : FM) (n : ℕ) (i : ℤ) : ℝ :=
  (readProfile η (grid n i) : ℝ) - readProfile η (grid n (i+1))

/-- β is the exponent on the q-th moment, not on its q-th root. -/
def edgeMoments (P : Measure FM) (M q β : ℝ) (K : ℝ≥0∞) : Prop :=
  ∀ n : ℕ, ∀ i ∈ edges n,
    (∫⁻ η, ENNReal.ofReal |diffAt η n i / M| ^ q ∂P) ≤
      K * ENNReal.ofReal (((1/2 : ℝ) ^ β) ^ n)

def edgePower (M q ρ : ℝ) (n : ℕ) (i : ℤ) (η : FM) : ℝ≥0∞ :=
  ENNReal.ofReal |(diffAt η n i / M) / ρ ^ n| ^ q

def scaleSum (M q ρ : ℝ) (η : FM) : ℝ≥0∞ :=
  1 + ∑' n, ∑ i ∈ edges n, edgePower M q ρ n i η

variable {P : Measure FM} {M q β ρ ζ : ℝ} {K : ℝ≥0∞}

theorem edgePower_meas (M q ρ : ℝ) (n : ℕ) (i : ℤ) :
    Measurable (edgePower M q ρ n i) := by
  have m (x : ℝ) : Measurable (fun η => (readProfile η x : ℝ)) :=
    profile_joint.comp (measurable_id.prodMk measurable_const)
  exact (continuous_abs.measurable.comp
    ((((m (grid n i)).sub (m (grid n (i+1)))).div_const M).div_const _)).ennreal_ofReal.pow_const q

theorem scaleSum_meas (M q ρ : ℝ) : Measurable (scaleSum M q ρ) :=
  measurable_const.add (Measurable.tsum fun n =>
    Finset.measurable_fun_sum _ fun i _ => edgePower_meas M q ρ n i)

theorem edgePower_mean (hq : 1 ≤ q) (hr : 0 < ρ) (h : edgeMoments P M q β K)
    (n : ℕ) (i : ℤ) (hi : i ∈ edges n) :
    (∫⁻ η, edgePower M q ρ n i η ∂P) ≤ K * ENNReal.ofReal ((ratio q β ρ)^n) := by
  have hp : 0 < (ρ ^ q) ^ n := by positivity
  have e (η : FM) : edgePower M q ρ n i η =
      ENNReal.ofReal |diffAt η n i / M| ^ q * (ENNReal.ofReal ((ρ ^ q) ^ n))⁻¹ := by
    rw [edgePower, abs_div, abs_of_pos (pow_pos hr n),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (zero_le_one.trans hq),
      Real.div_rpow (abs_nonneg _) (by positivity),
      ← Real.rpow_natCast_mul hr.le, mul_comm (n : ℝ), Real.rpow_mul_natCast hr.le,
      ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
        (zero_le_one.trans hq), div_eq_mul_inv]
  simp_rw [e]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne')]
  refine (mul_le_mul_left (h n i hi) _).trans_eq ?_
  rw [ratio, div_pow ((1 / 2 : ℝ) ^ β) (ρ ^ q), ENNReal.ofReal_div_of_pos hp,
    div_eq_mul_inv (ENNReal.ofReal _), mul_assoc]

theorem scaleSum_mean [IsProbabilityMeasure P] (hq : 1 ≤ q) (hr : 0 < ρ)
    (h : edgeMoments P M q β K) :
    (∫⁻ η, scaleSum M q ρ η ∂P) ≤ 1 + ∑' n, fee K (ratio q β ρ) n := by
  unfold scaleSum
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum (fun n => (Finset.measurable_fun_sum _ fun i _ =>
      edgePower_meas M q ρ n i).aemeasurable)]
  apply add_le_add le_rfl
  apply tsum_le_tsum
  intro n
  dsimp only
  rw [lintegral_finsetSum _ (fun i _ => edgePower_meas M q ρ n i)]
  refine (Finset.sum_le_sum (fun i hi => edgePower_mean hq hr h n i hi)).trans ?_
  have card : (edges n).card = 2*n*2^n := by
    rw [edges, Int.card_Ico, sub_neg_eq_add, ← two_mul, ← mul_assoc]
    norm_cast
  rw [Finset.sum_const, card, nsmul_eq_mul, fee, mul_pow, ← mul_assoc (2 * (n : ℝ)),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * n * 2 ^ n)]
  rw [show (2 : ℝ) * n * 2 ^ n = ↑(2*n*2^n : ℕ) by push_cast; rfl, ENNReal.ofReal_natCast]
  exact le_of_eq (mul_left_comm _ _ _)

theorem scaleSum_modulus (hM : 0 < M) (hq : 1 ≤ q) (hr : 0 < ρ) (hr' : ρ < 1)
    (hz : 0 < ζ) (he : (1/2 : ℝ) ^ ζ = ρ) {η : FM} (hf : scaleSum M q ρ η ≠ ∞) :
    modulusBound ζ ((scaleSum M q ρ η).toReal * factor 2 ρ * M)
      (fun x => readProfile η x) := by
  let b := scaleSum M q ρ η
  have pb : 0 < b.toReal := ENNReal.toReal_pos (by unfold b scaleSum; positivity) hf
  let g := fun x => (readProfile η x : ℝ) / M / b.toReal
  have cg : Continuous g :=
    ((NNReal.continuous_coe.comp (recoveredProfile η).continuous).div_const M).div_const _
  have ctrl : Controlled ρ (2+1) g := by
    intro n _ i hi
    let d := ENNReal.ofReal |(diffAt η n i / M) / ρ ^ n|
    have hd : d ≤ b := by
      rcases le_total d 1 with lo | big
      · exact lo.trans le_self_add
      have step : d ≤ edgePower M q ρ n i η := by
        change d ≤ d ^ q
        simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le big hq
      refine step.trans (le_trans ?_ le_add_self)
      refine le_trans ?_ (le_tsum (fun n => ∑ i ∈ edges n, edgePower M q ρ n i η) n)
      exact Finset.single_le_sum (f := fun i => edgePower M q ρ n i η) (fun _ _ => bot_le) hi
    have bound := (ENNReal.ofReal_le_iff_le_toReal hf).mp hd
    rw [abs_div, abs_of_pos (pow_pos hr _), div_le_iff₀ (pow_pos hr _), mul_comm] at bound
    unfold g
    rw [← sub_div, ← sub_div, abs_div, abs_of_pos pb, div_le_iff₀ pb]
    exact bound
  have pf := factor_pos 2 hr hr'
  refine ⟨mul_nonneg (mul_nonneg pb.le pf.le) hM.le, ?_⟩
  intro x hx y hy
  have bnd := modulus hr hr' hz he ctrl cg
    (show x ∈ Icc (-((2 : ℕ) : ℝ)) 2 by simpa using hx)
    (show y ∈ Icc (-((2 : ℕ) : ℝ)) 2 by simpa using hy)
  unfold g at bnd
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, ← sub_div, abs_div, abs_of_pos pb,
    div_le_iff₀ pb, abs_div, abs_of_pos hM, div_le_iff₀ hM] at bnd
  refine bnd.trans_eq ?_
  change _ = b.toReal * factor 2 ρ * M * |x-y| ^ ζ
  ring

/-- The exponent and first-moment factor are chosen before the law or
the mass scale. This is the quantifier order needed for truncation. -/
theorem holder_from_source (hq : 1 ≤ q) (hβ : 1 < β) (hk : K < ∞) :
    ∃ ζ B : ℝ, 0 < ζ ∧ 0 ≤ B ∧
      ∀ (P : Measure FM) [IsProbabilityMeasure P] (M : ℝ), 0 < M →
      edgeMoments P M q β K →
      ∃ J : FM → ℝ, Integrable J P ∧ (∫ η, J η ∂P) ≤ B * M ∧
        ∀ᵐ η ∂P, modulusBound ζ (J η) (fun x => readProfile η x) := by
  obtain ⟨ρ, hr, hr', ha⟩ := ratio_choice (zero_lt_one.trans_le hq) hβ
  let ζ := Real.log ρ / Real.log (1/2)
  have hl := Real.log_neg (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  have hz : 0 < ζ := div_pos_of_neg_of_neg (Real.log_neg hr hr') hl
  have he : (1/2 : ℝ)^ζ = ρ := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    unfold ζ
    rw [mul_div_cancel₀ _ hl.ne, Real.exp_log hr]
  let S := 1 + ∑' n, fee K (ratio q β ρ) n
  have hs : S ≠ ∞ := ENNReal.add_ne_top.mpr ⟨by simp, fee_finite hk.ne
    (by unfold ratio; positivity) ha⟩
  have pf := factor_pos 2 hr hr'
  refine ⟨ζ, S.toReal * factor 2 ρ, hz, mul_nonneg ENNReal.toReal_nonneg pf.le, ?_⟩
  intro P inst M hM h
  have e : (∫⁻ η, scaleSum M q ρ η ∂P) ≤ S := scaleSum_mean hq hr h
  have fin := e.trans_lt (lt_top_iff_ne_top.mpr hs)
  have ms := scaleSum_meas M q ρ
  have a := ae_lt_top ms fin.ne
  have i := (integrable_toReal_iff ms.aemeasurable (a.mono fun _ h => h.ne)).mpr fin.ne
  refine ⟨fun η => (scaleSum M q ρ η).toReal * factor 2 ρ * M,
    (i.mul_const _).mul_const _, ?_, a.mono fun _ hf => scaleSum_modulus hM hq hr hr' hz he hf.ne⟩
  rw [integral_mul_const, integral_mul_const, integral_toReal ms.aemeasurable a]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (ENNReal.toReal_mono hs e) pf.le) hM.le

end Unified.Local18
