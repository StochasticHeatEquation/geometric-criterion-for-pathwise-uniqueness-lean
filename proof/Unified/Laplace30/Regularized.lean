import Unified.Laplace30.GammaMix
import Unified.Laplace30.Derivatives

/-! Original regularized-laplace-measure-proof
Statement SHA256 59ba38816a1af3c42444436afe837ae6db6f19701e0f81e97c846cc3cdb0ac02.
The measure lives on ℝ, is concentrated on (0,∞), and is independent of r. -/

open MeasureTheory Real Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Unified.Laplace30

def kappa (ξ α γ : ℝ) : Measure ℝ :=
  mixture ξ γ (2-α*γ) (2-α) (α*γ*(α*γ-1)) +
  mixture ξ γ (2-α*γ+γ) (2-α) (α*γ*(1-γ)*ξ^γ)

instance (ξ α γ : ℝ) : SFinite (kappa ξ α γ) := by unfold kappa; infer_instance

theorem kappa_support (ξ α γ : ℝ) : ∀ᵐ z ∂kappa ξ α γ, 0 < z := by
  unfold kappa
  exact ae_add_measure_iff.mpr ⟨mixture_support .., mixture_support ..⟩

variable {ξ α γ : ℝ}

theorem kappa_transform (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2)
    (hγ : 0 < γ) (hl : 1 ≤ α*γ) (hu : γ < 1) {r : ℝ}
    (hr : 0 ≤ r) (he : 0 < r ∨ α = 2) :
    (∫⁻ z, ENNReal.ofReal (curvature r z) ∂kappa ξ α γ) =
      ENNReal.ofReal (second ξ α γ r) := by
  have ha0 : 0 < α := by linarith
  have hp : 0 < 2-α*γ := by nlinarith [mul_lt_mul_of_pos_left hu ha0]
  have hb := sub_nonneg.mpr ha'
  have e : 0 < r ∨ 2-α = 0 := he.imp id (fun h => by rw [h, sub_self])
  have h1 : 0 ≤ α*γ*(α*γ-1) := mul_nonneg (mul_pos ha0 hγ).le (sub_nonneg.mpr hl)
  have h2 : 0 ≤ α*γ*(1-γ)*ξ^γ :=
    mul_nonneg (mul_nonneg (mul_pos ha0 hγ).le (sub_nonneg.mpr hu.le))
      (Real.rpow_nonneg hξ.le _)
  have hx := add_pos_of_nonneg_of_pos hr hξ
  have hq : 0 ≤ 1-ξ^γ/(r+ξ)^γ := sub_nonneg.mpr
    ((div_le_one (Real.rpow_pos_of_pos hx _)).mpr (Real.rpow_le_rpow hξ.le (by linarith) hγ.le))
  unfold kappa
  rw [lintegral_add_measure, mixture_transform hξ hγ hp hb h1 hr e,
    mixture_transform hξ hγ (add_pos hp hγ) hb h2 hr e, second_eq hξ hγ hr he,
    ENNReal.ofReal_add (by positivity) (by positivity)]

theorem kappa_slope (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2)
    (hγ : 0 < γ) (hl : 1 ≤ α*γ) (hu : γ < 1) (r : ℝ) (hr : 0 ≤ r) :
    (∫⁻ z, ENNReal.ofReal (slope r z) ∂kappa ξ α γ) = ENNReal.ofReal (first ξ α γ r) := by
  refine integrate_transform (κ := kappa ξ α γ) (f := curvature) (F := slope)
    (d := second ξ α γ) (g := first ξ α γ)
    (kappa_support ..) (by unfold Function.uncurry curvature; fun_prop)
    (fun _ hz _ hs => integrate_curvature hz hs)
    (fun _ hs => first_deriv hξ hγ hs.le (Or.inl hs))
    (fun _ hs => second_nn hξ ha hγ hl hu hs.le)
    (fun _ hs => kappa_transform hξ ha ha' hγ hl hu hs.le (Or.inl hs)) ?_ hr
    (first_cont hξ ha hγ)
  simp [first, gap, Real.zero_rpow (sub_pos.mpr ha).ne']

theorem kappa_rate (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2)
    (hγ : 0 < γ) (hl : 1 ≤ α*γ) (hu : γ < 1) (r : ℝ) (hr : 0 ≤ r) :
    Integrable (psi r) (kappa ξ α γ) ∧
      (∫ z, psi r z ∂kappa ξ α γ) = rate ξ α γ r := by
  refine toReal_transform (by unfold psi; fun_prop)
    (ae_of_all _ (psi_nonneg r)) (Real.rpow_nonneg (gap_nn hξ hγ hr) _) ?_
  refine integrate_transform (κ := kappa ξ α γ) (f := slope) (F := psi)
    (d := first ξ α γ) (g := rate ξ α γ)
    (kappa_support ..) (by unfold Function.uncurry slope; fun_prop)
    (fun _ hz _ hs => integrate_slope hz hs)
    (fun _ hs => rate_deriv ha (add_pos hs hξ))
    (fun _ hs => first_nn hξ ha hγ hs.le)
    (fun s hs => kappa_slope hξ ha ha' hγ hl hu s hs.le) ?_ hr (rate_cont hξ ha)
  simp [rate, gap, Real.zero_rpow (show α ≠ 0 by linarith)]

/-- Full parameter range, including αγ=1 and the finite second moment at α=2. -/
theorem regularized_laplace_measure (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2)
    (hl : 1/α ≤ γ) (hu : γ < 1) :
    ∃ κ : Measure ℝ, SFinite κ ∧ (∀ᵐ z ∂κ, 0 < z) ∧
      Integrable (fun z => min (z^2) z) κ ∧
      (∀ r : ℝ, 0 ≤ r → Integrable (fun z => exp (-(r*z)) - 1 + r*z) κ ∧
        ((r+ξ)^γ - ξ^γ)^α = ∫ z, exp (-(r*z)) - 1 + r*z ∂κ) ∧
      (α = 2 → Integrable (fun z => z^2) κ ∧
        (∫ z, z^2 ∂κ) = deriv (deriv (rate ξ α γ)) 0 ∧
        Tendsto (deriv (deriv (rate ξ α γ))) (𝓝[>] (0:ℝ)) (𝓝 (∫ z, z^2 ∂κ))) := by
  have ha0 : 0 < α := by linarith
  have hg : 0 < γ := lt_of_lt_of_le (by positivity : 0 < 1/α) hl
  have hlo : 1 ≤ α*γ := by rw [mul_comm]; exact (div_le_iff₀ ha0).mp hl
  refine ⟨kappa ξ α γ, inferInstance, kappa_support ..,
    integrable_truncation (kappa_support ..)
      (kappa_slope hξ ha ha' hg hlo hu 1 zero_le_one), ?_, ?_⟩
  · intro r hr
    obtain ⟨hi,he⟩ := kappa_rate hξ ha ha' hg hlo hu r hr
    exact ⟨hi,he.symm⟩
  · intro he
    subst α
    have hm := kappa_transform hξ ha ha' hg hlo hu (r := 0) le_rfl (Or.inr rfl)
    simp only [curvature, zero_mul, neg_zero, exp_zero, mul_one] at hm
    obtain ⟨hi,heq⟩ := toReal_transform (f := fun z => z^2) (by fun_prop)
      (ae_of_all _ sq_nonneg) (second_nn hξ ha hg hlo hu (r := 0) le_rfl) hm
    refine ⟨hi, heq.trans (rate_second_at hξ ha hg (r := 0) le_rfl (Or.inr rfl)).symm, ?_⟩
    rw [heq]
    exact gaussian_right_limit hξ hg

/-- Literal positive-half-line version, with a nonzero measure, the rate
written out, and both the value at zero and the right-hand limit at α=2. -/
theorem regularized_laplace_measure_positive
    (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2) (hl : 1/α ≤ γ) (hu : γ < 1) :
    ∃ κ : Measure (Ioi (0 : ℝ)), κ ≠ 0 ∧
      Integrable (fun z : Ioi (0:ℝ) => min ((z:ℝ)^2) (z:ℝ)) κ ∧
      (∀ r : ℝ, 0 ≤ r → Integrable (fun z : Ioi (0:ℝ) => exp (-(r*(z:ℝ))) - 1 + r*(z:ℝ)) κ ∧
        ((r+ξ)^γ - ξ^γ)^α = ∫ z, exp (-(r*(z:ℝ))) - 1 + r*(z:ℝ) ∂κ) ∧
      (α = 2 → Integrable (fun z : Ioi (0:ℝ) => (z:ℝ)^2) κ ∧
        (∫ z, (z:ℝ)^2 ∂κ) = deriv (deriv (fun r : ℝ => ((r+ξ)^γ - ξ^γ)^α)) 0 ∧
        Tendsto (deriv (deriv (fun r : ℝ => ((r+ξ)^γ - ξ^γ)^α)))
          (𝓝[>] (0:ℝ)) (𝓝 (∫ z, (z:ℝ)^2 ∂κ))) := by
  obtain ⟨μ, _, hs, hm, hall, htwo⟩ := regularized_laplace_measure hξ ha ha' hl hu
  let κ : Measure (Ioi (0:ℝ)) := μ.comap Subtype.val
  have eq (f : ℝ → ℝ) : (∫ z, f (z:ℝ) ∂κ) = ∫ z, f z ∂μ := by
    have hres : μ.restrict (Ioi 0) = μ := Measure.restrict_eq_self_of_ae_mem hs
    exact (integral_subtype_comap measurableSet_Ioi f).trans (by rw [hres])
  have int (f : ℝ → ℝ) (hf : Integrable f μ) : Integrable (fun z : Ioi (0:ℝ) => f (z:ℝ)) κ :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp hf.integrableOn
  refine ⟨κ, ?_, int _ hm, ?_, ?_⟩
  · have ha0 : 0 < α := by linarith
    have hg : 0 < γ := lt_of_lt_of_le (by positivity : 0 < 1/α) hl
    have hp : 0 < ((1+ξ)^γ - ξ^γ)^α := Real.rpow_pos_of_pos (gap_pos hξ hg zero_lt_one) _
    have h := (hall 1 zero_le_one).2.trans (eq (psi 1)).symm
    intro hz
    rw [hz,integral_zero_measure] at h
    exact hp.ne' h
  · intro r hr
    exact ⟨int _ (hall r hr).1, (hall r hr).2.trans (eq (psi r)).symm⟩
  · intro h
    obtain ⟨hi,he,ht⟩ := htwo h
    have e := eq (fun z => z^2)
    refine ⟨int _ hi, e.trans he, ?_⟩
    rw [e]
    exact ht

end Unified.Laplace30
