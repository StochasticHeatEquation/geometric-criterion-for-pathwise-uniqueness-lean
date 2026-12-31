module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Averaged forward differences
Source: averaged-distribution.tex and averaged-distribution-proof.tex.
We differentiate the scalar translated pairing at zero. A strictly positive
derivative would give a uniform linear lower bound for all small positive
increments, contradicting the averaged error estimate.
-/

public section

open MeasureTheory Filter Set Function
open scoped Topology ContDiff

namespace SHEClosed
namespace Averaged

private theorem derivative_nonpos {J : ℝ → ℝ} {d : ℝ}
    (hJ : HasDerivAt J d 0) (hz : J 0 = 0)
    {h e : ℕ → ℝ} (hp : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝 0))
    (he : Tendsto (fun n ↦ e n / h n) atTop (𝓝 0))
    (ha : ∀ᶠ n in atTop, IntegrableOn (fun r ↦ J (h n * r)) (Icc 0 1) ∧
      (∫ r in Icc (0 : ℝ) 1, J (h n * r)) ≤ e n) : d ≤ 0 := by
  by_contra! hd
  obtain ⟨c, hc, hcd⟩ := exists_between hd
  obtain ⟨δ, hδ, hl⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hJ.tendsto_slope_zero_right.eventually (lt_mem_nhds hcd))
  obtain ⟨n, ⟨hi, hu⟩, hn, hen⟩ :=
    (ha.and ((ht.eventually (gt_mem_nhds hδ)).and
      (he.eventually (gt_mem_nhds (half_pos hc))))).exists
  have hn' := hp n
  have hlow : ∀ r ∈ Icc (0 : ℝ) 1, c * h n * r ≤ J (h n * r) := by
    intro r hr
    rcases hr.1.eq_or_lt with hr0 | hr0
    · simp [← hr0, hz]
    have hpos := mul_pos hn' hr0
    have hlt := hl (show h n * r ∈ Ioo 0 δ from
      ⟨hpos, (mul_le_of_le_one_right hn'.le hr.2).trans_lt hn⟩)
    change c < (h n * r)⁻¹ • (J (0 + h n * r) - J 0) at hlt
    rw [zero_add, hz, sub_zero, smul_eq_mul, inv_mul_eq_div] at hlt
    rw [mul_assoc]
    exact ((lt_div_iff₀ hpos).mp hlt).le
  have hbound := (integral_mono_ae (μ := volume.restrict (Icc (0 : ℝ) 1))
    (g := fun r ↦ J (h n * r))
    (show Integrable (fun r ↦ c * h n * r) (volume.restrict (Icc (0 : ℝ) 1)) from
      (continuous_const.mul continuous_id').integrableOn_Icc)
    hi ((ae_restrict_mem measurableSet_Icc).mono hlow)).trans hu
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id] at hbound
  linarith [(div_lt_iff₀ hn').mp hen]

private noncomputable def pairing (g φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s, g s * φ (s - t)) - Real.exp (t / 2) * ∫ s, g s * φ s

private theorem pairing_deriv {g φ : ℝ → ℝ} (hg : Integrable g)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    HasDerivAt (pairing g φ)
      (-(∫ s, g s * deriv φ s) - (∫ s, g s * φ s) / 2) 0 := by
  have hd : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hφ.continuous
  obtain ⟨D, hD⟩ := hc.deriv.exists_bound_of_continuous hd
  have hint (t : ℝ) : Integrable (fun s ↦ g s * φ (s - t)) :=
    hg.mul_bdd (hφ.continuous.comp (continuous_id'.sub continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun s ↦ hB (s - t))
  have hdint := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t s ↦ g s * φ (s - t)) (F' := fun t s ↦ -(g s * deriv φ (s - t)))
    (bound := fun s ↦ ‖g s‖ * D) (x₀ := (0 : ℝ)) (μ := volume)
    univ_mem (Eventually.of_forall fun t ↦ (hint t).aestronglyMeasurable) (hint 0)
    (hg.aestronglyMeasurable.mul
      (hd.comp (continuous_id'.sub continuous_const)).aestronglyMeasurable).neg
    (ae_of_all _ fun s t _ ↦ by
      rw [norm_neg, norm_mul]
      exact mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _))
    (hg.norm.mul_const D) (ae_of_all _ fun s t _ ↦ by
      have hh := ((hφ.differentiable one_ne_zero (s - t)).hasDerivAt.comp t
        ((hasDerivAt_id' t).const_sub s)).const_mul (g s)
      simpa [Function.comp_def] using hh)
  have hex := (((hasDerivAt_id' (0 : ℝ)).div_const 2).exp.mul_const (∫ s, g s * φ s))
  have hsub := hdint.2.sub hex
  simp only [sub_zero, integral_neg, zero_div, Real.exp_zero, one_mul] at hsub
  convert hsub using 1
  · rfl
  ring

private theorem test_average {g φ R : ℝ → ℝ} {a b h C : ℝ} (hg : Integrable g)
    (hφ : Continuous φ) (hp : ∀ s, 0 ≤ φ s) (hB : ∀ s, ‖φ s‖ ≤ C)
    (hs : tsupport φ ⊆ Icc a b) (hi : IntegrableOn R (Icc a b))
    (hr : ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ R s ∧
      (∫ r in Icc (0 : ℝ) 1, g (s + h * r) - Real.exp (h * r / 2) * g s) ≤ R s) :
    IntegrableOn (fun r ↦ pairing g φ (h * r)) (Icc 0 1) ∧
      (∫ r in Icc (0 : ℝ) 1, pairing g φ (h * r)) ≤ C * ∫ s in Icc a b, R s := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  let F (r s : ℝ) := (g (s + h * r) - Real.exp (h * r / 2) * g s) * φ s
  have hT : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.2 + h * p.1))
      (μ.prod volume) (μ.prod volume) := by
    apply (MeasurePreserving.id μ).skew_product (g := fun r s ↦ s + h * r)
    · exact (measurable_snd.add (measurable_const.mul measurable_fst))
    · exact ae_of_all _ fun r ↦ map_add_right_eq_self volume (h * r)
  have ht : Integrable (fun p : ℝ × ℝ ↦ g (p.2 + h * p.1)) (μ.prod volume) :=
    hT.integrable_comp_of_integrable (hg.comp_snd μ)
  have hex : Integrable (fun r ↦ Real.exp (h * r / 2)) μ :=
    (show Continuous (fun r ↦ Real.exp (h * r / 2)) by fun_prop).integrableOn_Icc
  have hF : Integrable (uncurry F) (μ.prod volume) :=
    (ht.sub (hex.mul_prod hg)).mul_bdd (hφ.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hB p.2)
  have heq : (fun r ↦ pairing g φ (h * r)) = (fun r ↦ ∫ s, F r s) := by
    funext r
    have hmul (f : ℝ → ℝ) (hf : Integrable f) : Integrable (fun s ↦ f s * φ s) :=
      hf.mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hB)
    simp only [F, sub_mul, pairing]
    rw [integral_sub (hmul _ (hg.comp_add_right _)) (hmul _ (hg.const_mul _))]
    rw [← integral_add_right_eq_self (fun s ↦ g s * φ (s - h * r)) (h * r)]
    simp only [add_sub_cancel_right, mul_assoc, integral_const_mul]
  rw [heq]
  refine ⟨hF.integral_prod_left, ?_⟩
  change (∫ r, ∫ s, F r s ∂volume ∂μ) ≤ _
  rw [integral_integral_swap hF, ← integral_indicator measurableSet_Icc, ← integral_const_mul]
  apply integral_mono_ae hF.integral_prod_right
    (((integrable_indicator_iff measurableSet_Icc).mpr hi).const_mul C)
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hr] with s hs'
  simp only [uncurry, F, integral_mul_const]
  by_cases hmem : s ∈ Icc a b
  · rw [indicator_of_mem hmem]
    refine (mul_le_mul_of_nonneg_right (hs' hmem).2 (hp s)).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hB s)) (hs' hmem).1
  · rw [indicator_of_notMem hmem, image_eq_zero_of_notMem_tsupport
      (mt (@hs s) hmem), mul_zero, mul_zero]

end Averaged

/-- Distributional form of the averaged inequality on the positive half-line.
Use global smooth test functions with compact topological support in the open
half-line (equivalently, zero extensions of test functions on that domain).
Values of the residual sequence before the eventual inequality are immaterial. -/
theorem averaged_distribution {G : ℝ → ℝ} (hG : LocallyIntegrableOn G (Ioi 0))
    {h : ℕ → ℝ} (hp : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝 0))
    (hav : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ R : ℕ → ℝ → ℝ,
      Tendsto (fun n ↦ (∫ s in Icc a b, R n s) / h n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, IntegrableOn (R n) (Icc a b) ∧
        ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ R n s ∧
          (∫ r in Icc (0 : ℝ) 1,
            G (s + h n * r) - Real.exp (h n * r / 2) * G s) ≤ R n s)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 0) (hpos : ∀ s, 0 ≤ φ s) :
    -(∫ s in Ioi (0 : ℝ), G s * deriv φ s) ≤ (∫ s in Ioi (0 : ℝ), G s * φ s) / 2 := by
  have hK : IsCompact (insert (1 : ℝ) (tsupport φ)) := (show IsCompact (tsupport φ) from hc).insert 1
  obtain ⟨a, ha⟩ := hK.exists_isLeast (insert_nonempty _ _)
  obtain ⟨b, hb⟩ := hK.exists_isGreatest (insert_nonempty _ _)
  have ha0 : 0 < a := by
    rcases ha.1 with h1 | h1
    · exact h1.symm ▸ zero_lt_one
    · exact hs h1
  have hs' : tsupport φ ⊆ Icc a b := fun s hmem ↦
    ⟨ha.2 (mem_insert_of_mem _ hmem), hb.2 (mem_insert_of_mem _ hmem)⟩
  obtain ⟨R, he, hr⟩ := hav a b ha0 (ha.2 hb.1)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  let g := (Icc a (b+1)).indicator G
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Icc).mpr
    (hG.integrableOn_compact_subset (fun _ hx ↦ lt_of_lt_of_le ha0 hx.1) isCompact_Icc)
  have htest (f : ℝ → ℝ) (hf : support f ⊆ tsupport φ) :
      (∫ s in Ioi (0 : ℝ), G s * f s) = ∫ s, g s * f s := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hn ↦
      mul_eq_zero_of_right _ (notMem_support.mp (mt (fun hfs ↦ hs (hf hfs)) hn)))]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hz : f s = 0
    · simp [hz]
    have hm := hs' (hf hz)
    rw [show g s = G s from indicator_of_mem
      (show s ∈ Icc a (b+1) from ⟨hm.1, hm.2.trans (le_add_of_nonneg_right zero_le_one)⟩) _]
  rw [htest _ support_deriv_subset, htest _ (subset_tsupport φ), ← sub_nonpos]
  apply Averaged.derivative_nonpos
    (Averaged.pairing_deriv hg (hφ.of_le (by simp)) hc)
    (by simp [Averaged.pairing]) hp ht (e := fun n ↦ C * ∫ s in Icc a b, R n s)
  · simpa only [mul_div_assoc, mul_zero] using he.const_mul C
  filter_upwards [hr, ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hn1
  apply Averaged.test_average hg hφ.continuous hpos hC hs' hn.1
  filter_upwards [hn.2, ae_restrict_mem measurableSet_Icc] with s hsn hmem
  refine ⟨hsn.1, le_trans (le_of_eq ?_) hsn.2⟩
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr'
  have ht0 := mul_nonneg (hp n).le hr'.1
  have ht1 := (mul_le_of_le_one_right (hp n).le hr'.2).trans hn1.le
  have hm : s ∈ Icc a (b+1) := ⟨hmem.1, hmem.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have hm' : s + h n * r ∈ Icc a (b+1) :=
    ⟨hmem.1.trans (le_add_of_nonneg_right ht0), add_le_add hmem.2 ht1⟩
  simp only [g, indicator_of_mem hm, indicator_of_mem hm']

end SHEClosed
