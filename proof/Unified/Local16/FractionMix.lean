import Unified.Local16.FractionIntegral
import Unified.Local16.EntropyRate

/-! Evaluate the fractional Laplace mixture and compare its source with
the relative clock. At zero mass the comparison needs no division. -/
open MeasureTheory Set Filter Real Unified.Stable Unified.Couple
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {q : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
  {M : Ω → ℝ} {a : Index}

def fracPrice (a : Index) (q x : ℝ) :=
  ∫⁻ c in Ioi (0:ℝ), ENNReal.ofReal (c^(a.val-q-1) * exp (-(c*x)))

theorem fracPrice_meas (a : Index) (q : ℝ) : Measurable (fracPrice a q) := by
  have h : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (z.2^(a.val-q-1) * exp (-(z.2*z.1)))) := by fun_prop
  exact h.lintegral_prod_right' (ν := volume.restrict (Ioi 0))

theorem mix_fraction (hq : 0 < q) (hq' : q < 1) (hm : Measurable M)
    (hn : ∀ᵐ ω ∂P, 0 ≤ M ω) :
    (∫⁻ c in Ioi (0:ℝ), fracWt q c * ∫⁻ ω, ENNReal.ofReal (1 - exp (-(c*M ω))) ∂P) =
      ENNReal.ofReal (fracNorm q) * ∫⁻ ω, ENNReal.ofReal ((M ω)^q) ∂P := by
  let G := fun (c : ℝ) ω => fracWt q c * ENNReal.ofReal (1 - exp (-(c*M ω)))
  have hg : Measurable (Function.uncurry G) := by unfold G fracWt Function.uncurry; fun_prop
  calc
    _ = ∫⁻ c in Ioi (0:ℝ), ∫⁻ ω, G c ω ∂P := by
      refine lintegral_congr fun c => ?_
      exact (lintegral_const_mul' _ _ (show fracWt q c ≠ ∞ from ENNReal.ofReal_ne_top)).symm
    _ = _ := by
      rw [lintegral_lintegral_swap hg.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr_ae (hn.mono fun _ h => fraction_integral hq hq' h)

theorem frac_scale (a : Index) (q : ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) (u : ℝ≥0∞) :
    fracWt q c * (ENNReal.ofReal (exp (-(c*x))) * ENNReal.ofReal (c^a.val * u.toReal)) =
      ENNReal.ofReal (c^(a.val-q-1) * exp (-(c*x))) * ENNReal.ofReal u.toReal := by
  unfold fracWt
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),Real.rpow_sub hc,Real.rpow_sub hc,
    Real.rpow_one,Real.rpow_neg hc.le]
  congr 1
  ring

omit m in
theorem frac_rate_eq (a : Index) (hq : 0 < q) (hq' : q < 1)
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω} {A : Set ℝ} {ξ γ : ℝ}
    (p : ℝ≥0 × Ω) (hf : powerRate a (positiveGap A ξ γ u v) p < ∞) :
    ENNReal.ofReal (fracNorm q) * (ENNReal.ofReal (fracRate a q) *
      (ENNReal.ofReal (leftGap X Y p ^ q) * powerRate a (relative A ξ γ X Y u v) p)) ≤
      fracPrice a q (leftGap X Y p) *
        ENNReal.ofReal (powerRate a (positiveGap A ξ γ u v) p).toReal := by
  have hn : 0 ≤ leftGap X Y p := ENNReal.toReal_nonneg
  rcases hn.eq_or_lt with h|h
  · simp [← h,Real.zero_rpow hq.ne']
  have h₁ := sub_pos.mpr (hq'.trans a.property.1)
  have h₂ := Gamma_pos_of_pos h₁
  have hN := fracNorm_pos hq hq'
  have he : fracNorm q * fracRate a q = Gamma (a.val-q) := by
    unfold fracRate
    field_simp
  rw [fracPrice,gamma_mix h₁ h,show -(a.val-q) = q-a.val by ring,Real.rpow_sub h,
    ENNReal.ofReal_toReal hf.ne,relative_rate_eq a h,← mul_assoc,
    ← ENNReal.ofReal_mul hN.le,he,ENNReal.ofReal_mul h₂.le,
    ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos h _),div_eq_mul_inv,div_eq_mul_inv]
  exact le_of_eq (by ac_rfl)

end Unified.Local16
