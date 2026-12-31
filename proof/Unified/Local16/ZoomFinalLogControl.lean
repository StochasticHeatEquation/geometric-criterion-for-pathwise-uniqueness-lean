import Unified.Local16.ZoomFinalBounds

open MeasureTheory Set Unified.Gaussian
open scoped ContDiff
noncomputable section
namespace Unified.Local16.Control

variable {n : ℕ} {χ : ℝ → ℝ} {ψ : Fin n → ℝ → ℝ} {η : ℝ}

/-- Last potential of v8 zoom-access-proof in the physical coordinates. -/
def zoomFinalA (η : ℝ) (χ : ℝ → ℝ) (ψ : Fin n → ℝ → ℝ)
    (d : Fin n → ℝ) (ξ : FiniteMeasure ℝ) (x : ℝ) :=
  Real.log (1 - (1-η) * χ x + ∑ i, d i * ψ i x / pair ξ (ψ i))

/-- The compact set and both bounds in short_spatial are chosen even before the
positive masses. At D = 32 the other start parameter is supplied by freeTarget. -/
theorem zoom_final_log_control
    (he : η ∈ Ioo (0:ℝ) 1) (hc : IsTest χ) (hc' : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, IsTest (ψ i)) (hp' : ∀ i x, ψ i x ∈ Icc (0:ℝ) 1) :
    ∃ (S : Set ℝ) (K L : ℝ), IsCompact S ∧ 0 ≤ K ∧ 0 ≤ L ∧
    ∀ d : Fin n → ℝ, (∀ i, 0 < d i) → ∀ ξ : FiniteMeasure ℝ,
      (∀ i, 2*d i ≤ pair ξ (ψ i)) →
      let A := zoomFinalA η χ ψ d ξ
      (∀ x, η ≤ 1 - (1-η) * χ x + ∑ i, d i * ψ i x / pair ξ (ψ i)) ∧
      (∀ x, Real.exp (A x) = 1 - (1-η) * χ x + ∑ i, d i * ψ i x / pair ξ (ψ i)) ∧
      ContDiff ℝ ∞ A ∧ Function.support A ⊆ S ∧ (∀ x, |A x| ≤ K) ∧
      (∀ x, |deriv A x| ≤ L) ∧ (∀ x, |deriv (deriv A) x| ≤ L) := by
  let S := tsupport χ ∪ ⋃ i, tsupport (ψ i)
  have hs : IsCompact S := (show IsCompact (tsupport χ) from hc.2).union
    (isCompact_iUnion fun i => (hp i).2)
  obtain ⟨H,hh,hu⟩ := zoomBlend_uniform hc hp
  let B := 1 + (n:ℝ)/2
  have hb : 0 ≤ B := by unfold B; positivity
  have he₀ := he.1
  refine ⟨S,|Real.log η| + |Real.log B|,max (H / η) ((H * B + H * H) / η^2),
    hs,add_nonneg (abs_nonneg _) (abs_nonneg _),le_max_of_le_left (div_nonneg hh he₀.le),?_⟩
  intro d hd ξ hξ
  let r := fun i => d i / pair ξ (ψ i)
  have hr (i) : r i ∈ Icc (0:ℝ) (1/2) := by
    have hpos := (mul_pos (by norm_num : (0:ℝ) < 2) (hd i)).trans_le (hξ i)
    exact ⟨div_nonneg (hd i).le hpos.le,(div_le_iff₀ hpos).mpr (by linarith [hξ i])⟩
  have ha : 1-η ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr he.2.le,sub_le_self _ he₀.le⟩
  let f := zoomBlend 1 (1-η) χ ψ r
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_const.sub (contDiff_const.mul hc.1)).add
      (ContDiff.sum (f := fun i y => r i * ψ i y) fun i _ =>
        contDiff_const.mul (hp i).1)
  have heq (x) : f x = 1 - (1-η) * χ x + ∑ i, d i * ψ i x / pair ξ (ψ i) := by
    unfold f zoomBlend
    congr 1
    exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
  have hval (x) : f x ∈ Icc η B := by
    constructor
    · refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hr i).1 (hp' i x).1)
      linarith [mul_le_of_le_one_right ha.1 (hc' x).2]
    · refine add_le_add (sub_le_self _ (mul_nonneg ha.1 (hc' x).1)) ?_
      calc
        ∑ i, r i * ψ i x ≤ ∑ _i : Fin n, (1:ℝ)/2 :=
          Finset.sum_le_sum fun i _ =>
            (mul_le_of_le_one_right (hr i).1 (hp' i x).2).trans (hr i).2
        _ = (n:ℝ)/2 := by simp [div_eq_mul_inv]
  have hl (x) := (hval x).1
  obtain ⟨h₁,h₂⟩ := hu _ ha r hr
  obtain ⟨ha',hk,hl₁,hl₂⟩ := zoom_log_bounds hf he₀ hb hh hval h₁ h₂
  have hA : zoomFinalA η χ ψ d ξ = fun x => Real.log (f x) := by
    funext x
    rw [heq]
    rfl
  rw [hA]
  refine ⟨fun x => (hl x).trans_eq (heq x),fun x =>
    (Real.exp_log (he₀.trans_le (hl x))).trans (heq x),ha',?_,hk,hl₁,hl₂⟩
  intro x hx
  by_contra h
  have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hx' => h (Or.inl hx')
  have hzero (i) : ψ i x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx' => h (Or.inr (mem_iUnion.mpr ⟨i,hx'⟩))
  exact hx (by simp [f,zoomBlend,hz,hzero])

end Unified.Local16.Control
