import L44.Inputs

open MeasureTheory Set Filter

namespace Unified.DotTakeover.L44
namespace Cone

variable {α : Type*} [MeasurableSpace α]

structure Contract (μ : Measure α) (θ : ℝ) (T : (α → ℝ) → α → ℝ) : Prop where
  mono : ∀ {f g : α → ℝ}, Integrable f μ → Integrable g μ →
    (∀ᵐ x ∂μ, f x ≤ g x) → ∀ᵐ x ∂μ, T f x ≤ T g x
  sub : ∀ {f g : α → ℝ}, Integrable f μ → Integrable g μ →
    ∀ᵐ x ∂μ, T (f - g) x = T f x - T g x
  bound : ∀ {f : α → ℝ}, Integrable f μ → (∀ᵐ x ∂μ, 0 ≤ f x) →
    Integrable (T f) μ ∧ (∫ x, T f x ∂μ) ≤ θ * (∫ x, f x ∂μ)

variable {μ : Measure α} {θ : ℝ}
variable {T A B : (α → ℝ) → α → ℝ}
variable {u v g h : α → ℝ}

theorem Contract.compare_of_sub (hT : Contract μ θ T)
    (hθ : θ < 1) (hu : Integrable u μ) (hv : Integrable v μ)
    (hs : ∀ᵐ x ∂μ, u x - v x ≤ T u x - T v x) :
    ∀ᵐ x ∂μ, u x ≤ v x := by
  let d : α → ℝ := u - v
  let p : α → ℝ := fun x => max (d x) 0
  have hd : Integrable d μ := hu.sub hv
  have hp : Integrable p μ := by
    have hh : Integrable (fun x => (d x + ‖d x‖) * (2 : ℝ)⁻¹) μ :=
      (hd.add hd.norm).mul_const _
    refine hh.congr ?_
    filter_upwards with x
    change (d x + ‖d x‖) * (2 : ℝ)⁻¹ = max (d x) 0
    rw [Real.norm_eq_abs, ← div_eq_mul_inv]
    rcases le_total (d x) 0 with hx | hx
    · rw [abs_of_nonpos hx, max_eq_right hx, add_neg_cancel, zero_div]
    · rw [abs_of_nonneg hx, max_eq_left hx, add_self_div_two]
  have h0 : Integrable (0 : α → ℝ) μ := by
    simpa only [sub_self] using (show Integrable (u - u) μ from hu.sub hu)
  have hT0 : ∀ᵐ x ∂μ, T 0 x = 0 := by
    simpa only [sub_self] using hT.sub hu hu
  have hp0 : ∀ᵐ x ∂μ, 0 ≤ p x := Eventually.of_forall fun x => le_max_right _ _
  have hdp : ∀ᵐ x ∂μ, d x ≤ p x := Eventually.of_forall fun x => le_max_left _ _
  have hle : ∀ᵐ x ∂μ, p x ≤ T p x := by
    filter_upwards [hs, hT.sub hu hv, hT.mono hd hp hdp,
      hT.mono h0 hp hp0, hT0] with x hx he hm hn hz
    exact max_le (hx.trans ((le_of_eq he.symm).trans hm)) ((le_of_eq hz.symm).trans hn)
  obtain ⟨hTp, hb⟩ := hT.bound hp hp0
  have hi : (∫ x, p x ∂μ) ≤ θ * (∫ x, p x ∂μ) :=
    (integral_mono_ae hp hTp hle).trans hb
  have hiz : (∫ x, p x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hp0)
    apply le_of_not_gt
    intro hpos
    have hlt := mul_lt_mul_of_pos_right hθ hpos
    rw [one_mul] at hlt
    exact (not_lt_of_ge hi) hlt
  have hpz : ∀ᵐ x ∂μ, p x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hp0 hp).mp hiz
  filter_upwards [hdp, hpz] with x hx hz
  exact sub_nonpos.mp (hx.trans (le_of_eq hz))

theorem compare
    (hθ : θ < 1)
    (hA : Contract μ θ A) (hB : Contract μ θ B)
    (hAB : ∀ {f : α → ℝ}, Integrable f μ →
      (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, A f x ≤ B f x)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hgh : ∀ᵐ x ∂μ, 0 ≤ g x ∧ g x ≤ h x)
    (heu : ∀ᵐ x ∂μ, u x = g x + A u x)
    (hev : ∀ᵐ x ∂μ, v x = h x + B v x) :
    ∀ᵐ x ∂μ, 0 ≤ u x ∧ u x ≤ v x := by
  have h0 : Integrable (0 : α → ℝ) μ := by
    simpa only [sub_self] using (show Integrable (u - u) μ from hu.sub hu)
  have hA0 : ∀ᵐ x ∂μ, A 0 x = 0 := by
    simpa only [sub_self] using hA.sub hu hu
  have hu0 : ∀ᵐ x ∂μ, 0 ≤ u x := by
    refine hA.compare_of_sub hθ h0 hu ?_
    filter_upwards [hgh, heu, hA0] with x hx he hz
    change (0 : ℝ) - u x ≤ A 0 x - A u x
    rw [he, hz]
    exact sub_le_sub le_rfl (le_add_of_nonneg_left hx.1)
  have huv : ∀ᵐ x ∂μ, u x ≤ v x := by
    refine hB.compare_of_sub hθ hu hv ?_
    filter_upwards [hgh, heu, hev, hAB hu hu0] with x hx he hf hab
    rw [he, hf]
    calc
      _ ≤ (h x + B u x) - (h x + B v x) :=
        sub_le_sub (add_le_add hx.2 hab) le_rfl
      _ = B u x - B v x := add_sub_add_left_eq_sub _ _ _
  filter_upwards [hu0, huv] with x hx hy
  exact ⟨hx, hy⟩

end Cone
end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.Cone.Contract.compare_of_sub
#print axioms Unified.DotTakeover.L44.Cone.compare
