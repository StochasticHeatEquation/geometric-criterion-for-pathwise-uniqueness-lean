import Unified.Laplace30.Regularized
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniform removal of the small-jump cutoff. This estimate is independent
of the forward and dual laws and needs no α-moment at infinity. -/

open MeasureTheory Real Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Unified.Laplace30

def cutoff (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
def truncated (κ : Measure ℝ) (n : ℕ) (x : ℝ) :=
  ∫ z in Ici (cutoff n), psi x z ∂κ
def small (κ : Measure ℝ) (n : ℕ) :=
  ∫ z in Iio (cutoff n), min (z^2) z ∂κ

structure Represents (κ : Measure ℝ) (ξ α γ : ℝ) : Prop where
  support : ∀ᵐ z ∂κ, 0 < z
  moment : Integrable (fun z => min (z^2) z) κ
  identity : ∀ x : ℝ, 0 ≤ x → Integrable (psi x) κ ∧ (∫ z, psi x z ∂κ) = rate ξ α γ x

variable {κ : Measure ℝ} {ξ α γ : ℝ}

theorem exists_represents (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2)
    (hl : 1/α ≤ γ) (hu : γ < 1) : ∃ κ, Represents κ ξ α γ := by
  obtain ⟨κ,_,hs,hi,he,_⟩ := regularized_laplace_measure hξ ha ha' hl hu
  exact ⟨κ,hs,hi,fun x hx => ⟨(he x hx).1,(he x hx).2.symm⟩⟩

theorem represents_kappa (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2)
    (hl : 1/α ≤ γ) (hu : γ < 1) : Represents (kappa ξ α γ) ξ α γ := by
  have ha0 : 0 < α := by linarith
  have hg : 0 < γ := lt_of_lt_of_le (by positivity : 0 < 1/α) hl
  have hlo : 1 ≤ α*γ := by rw [mul_comm]; exact (div_le_iff₀ ha0).mp hl
  exact ⟨kappa_support .., integrable_truncation (kappa_support ..)
    (kappa_slope hξ ha ha' hg hlo hu 1 zero_le_one), kappa_rate hξ ha ha' hg hlo hu⟩

theorem cutoff_pos (n : ℕ) : 0 < cutoff n := by unfold cutoff; positivity

theorem cutoff_le (n : ℕ) : cutoff n ≤ 1 :=
  (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (le_add_of_nonneg_left (by positivity))

theorem cutoff_limit : Tendsto cutoff atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem Represents.above (h : Represents κ ξ α γ) {d : ℝ} (hd : 0 < d) :
    Integrable (fun z => z) (κ.restrict (Ici d)) := by
  have hm := h.moment.integrableOn (s := Ici d)
  refine (hm.const_mul (max 1 (1/d))).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := κ) measurableSet_Ici] with z hz
  change d ≤ z at hz
  have hz0 := hd.trans_le hz
  rw [Real.norm_of_nonneg hz0.le]
  change z ≤ max 1 (1/d) * min (z^2) z
  rcases le_total (z^2) z with hle | hle
  · rw [min_eq_left hle]
    calc
      _ ≤ (1/d) * z^2 := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hd]
        nlinarith [mul_le_mul_of_nonneg_left hz hz0.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · rw [min_eq_right hle]
    exact le_mul_of_one_le_left hz0.le (le_max_left _ _)

theorem Represents.small_tendsto (h : Represents κ ξ α γ) :
    Tendsto (small κ) atTop (𝓝 0) := by
  let m := fun z : ℝ => min (z^2) z
  have hi : Integrable m κ := h.moment
  have H : Tendsto (fun n => ∫ z, (Iio (cutoff n)).indicator m z ∂κ)
      atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂κ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖m z‖)
      (fun n => (hi.indicator measurableSet_Iio).aestronglyMeasurable) hi.norm ?_ ?_
    · intro n
      filter_upwards with z
      by_cases hz : z ∈ Iio (cutoff n)
      · rw [indicator_of_mem hz]
      · rw [indicator_of_notMem hz, norm_zero]; exact norm_nonneg _
    · filter_upwards [h.support] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutoff_limit.eventually (gt_mem_nhds hz)] with n hn
      exact (indicator_of_notMem (not_lt.mpr hn.le : z ∉ Iio (cutoff n)) m).symm
  simpa only [integral_indicator measurableSet_Iio, integral_zero, m] using! H

theorem psi_quadratic {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    psi x z ≤ x^2 * z^2 := by
  let t := x*z
  have ht : 0 ≤ t := mul_nonneg hx hz
  have ha : (t + 1) * exp (-t) ≤ 1 := by
    calc
      _ ≤ exp t * exp (-t) := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_pos _).le
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hn : t^3 ≥ 0 := by positivity
  rw [← mul_pow]
  change exp (-t) - 1 + t ≤ t^2
  apply le_of_mul_le_mul_left _ (show 0 < t+1 by positivity)
  nlinarith

theorem Represents.remainder (h : Represents κ ξ α γ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ rate ξ α γ x - truncated κ n x ∧
    rate ξ α γ x - truncated κ n x ≤ x^2 * small κ n := by
  obtain ⟨hi,he⟩ := h.identity x hx
  have heq : rate ξ α γ x - truncated κ n x =
      ∫ z in Iio (cutoff n), psi x z ∂κ := by
    unfold truncated
    rw [← he, ← setIntegral_compl measurableSet_Ici hi, compl_Ici]
  rw [heq]
  refine ⟨integral_nonneg (psi_nonneg x),?_⟩
  unfold small
  rw [← integral_const_mul]
  apply integral_mono_ae hi.integrableOn (h.moment.integrableOn.const_mul _)
  filter_upwards [ae_restrict_mem (μ := κ) measurableSet_Iio,
    ae_restrict_of_ae h.support] with z hz hp
  have hz' : z ≤ 1 := (le_of_lt hz).trans (cutoff_le n)
  rw [min_eq_left (show z^2 ≤ z by nlinarith)]
  exact psi_quadratic hx hp.le

theorem Represents.uniform_remainder (h : Represents κ ξ α γ)
    (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2) (hg : 0 < γ) (hu : γ < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x : ℝ, 0 ≤ x →
      0 ≤ rate ξ α γ x - truncated κ n x ∧
      rate ξ α γ x - truncated κ n x ≤ δ * x^α := by
  have ha0 : 0 < α := by linarith
  have hex : 0 < α - γ*α := by nlinarith
  obtain ⟨M,hM,hlarge⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_neg_atTop hex).eventually (gt_mem_nhds hδ))).exists
  have hM0 : 0 < M := by linarith
  have hsmall := h.small_tendsto.const_mul (M^(2-α))
  rw [mul_zero] at hsmall
  filter_upwards [hsmall.eventually (gt_mem_nhds hδ)] with n hn x hx
  refine ⟨(h.remainder n hx).1,?_⟩
  rcases le_total x M with hle | hle
  · have hn0 : 0 ≤ small κ n := integral_nonneg_of_ae
      ((ae_restrict_of_ae h.support).mono fun z hz => le_min (sq_nonneg _) hz.le)
    calc
      _ ≤ x^2 * small κ n := (h.remainder n hx).2
      _ = x^(2-α) * x^α * small κ n := by
        rw [← Real.rpow_add_of_nonneg hx (sub_nonneg.mpr ha') ha0.le,
          sub_add_cancel, Real.rpow_two]
      _ ≤ M^(2-α) * x^α * small κ n := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hle (sub_nonneg.mpr ha'))
          (Real.rpow_nonneg hx _)) hn0
      _ = M^(2-α) * small κ n * x^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hn.le (Real.rpow_nonneg hx _)
  · have hx' := hM0.trans_le hle
    have hr : x^(-(α-γ*α)) ≤ δ :=
      (Real.rpow_le_rpow_of_nonpos hM0 hle (neg_nonpos.mpr hex.le)).trans hlarge.le
    have hgx : gap ξ γ x ≤ x^γ :=
      sub_le_iff_le_add.mpr (Real.rpow_add_le_add_rpow hx hξ.le hg.le hu.le)
    calc
      _ ≤ rate ξ α γ x := sub_le_self _ (integral_nonneg (psi_nonneg x))
      _ ≤ (x^γ)^α := Real.rpow_le_rpow (gap_nn hξ hg hx) hgx ha0.le
      _ = x^(-(α-γ*α)) * x^α := by
        rw [← Real.rpow_mul hx, ← Real.rpow_add hx', show -(α-γ*α)+α = γ*α by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hx _)

end Unified.Laplace30
