import Unified.Laplace30.Cutoff

/-! A direct rate of convergence for the actual cutoff 1/(n+1).
No continuity modulus for the measure is an input. -/

open MeasureTheory Set Real
noncomputable section
namespace Unified.Laplace30

theorem psi_lower {x z : ℝ} (h : x*z ≤ 1) :
    x^2 * z^2 ≤ 4 * psi x z := by
  have h1 := Real.add_one_le_exp (-(x*z)/2)
  have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ -(x*z)/2+1) h1 2
  rw [pow_two (Real.exp _),← Real.exp_add, show -(x*z)/2+ -(x*z)/2 = -(x*z) by ring] at h2
  unfold psi
  nlinarith

theorem rate_upper {ξ α γ r : ℝ} (hξ : 0 < ξ) (ha : 0 < α)
    (hg : 0 < γ) (hu : γ < 1) (hr : 0 ≤ r) : rate ξ α γ r ≤ r^(γ*α) := by
  have hgap : gap ξ γ r ≤ r^γ :=
    sub_le_iff_le_add.mpr (Real.rpow_add_le_add_rpow hr hξ.le hg.le hu.le)
  rw [Real.rpow_mul hr]
  exact Real.rpow_le_rpow (gap_nn hξ hg hr) hgap ha.le

theorem psi_rescale {α x z M : ℝ}
    (ha : 0 < α) (ha' : α ≤ 2) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hm : 0 < M) (hle : x ≤ M) (hs : z ≤ 1/M) :
    psi x z ≤ 4 * (x/M)^α * psi M z := by
  have hsmall : M*z ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hm).mp hs
  have hpow : (x/M)^2 ≤ (x/M)^α := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hx hm.le)
      ((div_le_one hm).mpr hle) ha.le ha'
  calc
    _ ≤ x^2 * z^2 := psi_quadratic hx hz
    _ = (x/M)^2 * (M^2 * z^2) := by field_simp
    _ ≤ (x/M)^α * (4*psi M z) :=
      mul_le_mul hpow (psi_lower hsmall) (by positivity) (by positivity)
    _ = _ := by ring

theorem Represents.rate_cutoff {κ : Measure ℝ} {ξ α γ x : ℝ}
    (h : Represents κ ξ α γ) (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 0 < γ) (hu : γ < 1) (n : ℕ) (hx : 0 ≤ x) :
    0 ≤ rate ξ α γ x - truncated κ n x ∧
    rate ξ α γ x - truncated κ n x ≤
      (4 * ((n:ℝ)+1)^(-(α-γ*α))) * x^α := by
  have ha0 : 0 < α := by linarith
  have hd : 0 < α-γ*α := by nlinarith
  let M := (n:ℝ)+1
  have hm : 0 < M := by unfold M; positivity
  refine ⟨(h.remainder n hx).1,?_⟩
  change rate ξ α γ x - truncated κ n x ≤ (4*M^(-(α-γ*α))) * x^α
  rcases le_total x M with hl | hl
  · obtain ⟨hi,he⟩ := h.identity x hx
    obtain ⟨hM,eM⟩ := h.identity M hm.le
    let A := Iio (cutoff n)
    let c := 4 * (x/M)^α
    have hc : 0 ≤ c := by unfold c; positivity
    have heq : rate ξ α γ x - truncated κ n x = ∫ z in A, psi x z ∂κ := by
      unfold truncated A
      rw [← he, ← setIntegral_compl measurableSet_Ici hi, compl_Ici]
    have hs : psi x ≤ᵐ[κ.restrict A] fun z => c * psi M z := by
      filter_upwards [ae_restrict_mem (μ := κ) (show MeasurableSet A from measurableSet_Iio),
        ae_restrict_of_ae h.support] with z hmem hz
      exact psi_rescale ha0 ha' hx hz.le hm hl (le_of_lt hmem)
    calc
      _ = _ := heq
      _ ≤ ∫ z in A, c * psi M z ∂κ :=
        integral_mono_ae hi.integrableOn (hM.integrableOn.const_mul c) hs
      _ ≤ ∫ z, c * psi M z ∂κ :=
        integral_mono_measure Measure.restrict_le_self
          (ae_of_all _ fun z => mul_nonneg hc (psi_nonneg M z)) (hM.const_mul c)
      _ = c * rate ξ α γ M := by rw [integral_const_mul,eM]
      _ ≤ c * M^(γ*α) := mul_le_mul_of_nonneg_left (rate_upper hξ ha0 hg hu hm.le) hc
      _ = _ := by
        unfold c
        rw [Real.div_rpow hx hm.le, show -(α-γ*α) = γ*α-α by ring, Real.rpow_sub hm]
        ring
  · have hx' : 0 < x := hm.trans_le hl
    have hp := Real.rpow_le_rpow_of_nonpos hm hl (neg_nonpos.mpr hd.le)
    calc
      _ ≤ rate ξ α γ x := sub_le_self _ (integral_nonneg (psi_nonneg x))
      _ ≤ x^(γ*α) := rate_upper hξ ha0 hg hu hx
      _ = x^(-(α-γ*α)) * x^α := by
        rw [← Real.rpow_add hx',show -(α-γ*α)+α = γ*α by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (hp.trans (le_mul_of_one_le_left (by positivity) (by norm_num))) (by positivity)

end Unified.Laplace30
