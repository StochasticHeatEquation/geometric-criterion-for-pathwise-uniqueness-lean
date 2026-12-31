import Unified.Local16.ZoomFinalLogControl
import Unified.Local16.FirstAmplification
import Unified.Local16.FreeKernel

open MeasureTheory ProbabilityTheory Set Unified.Gaussian Unified.Stable Unified.Shift SheTheorem
open scoped ContDiff NNReal
noncomputable section
namespace Unified.Local16.Control

variable {n : ℕ} {χ : ℝ → ℝ} {ψ : Fin n → ℝ → ℝ} {η ε γ : ℝ}

/-- Terminal states passing the finite family of physical readings, for a fixed start. -/
def zoomFinalEvent {m : ℕ} (A : ℝ → ℝ) (ξ : FiniteMeasure ℝ) (f : Fin m → ℝ → ℝ)
    (ε : ℝ) : Set (FiniteMeasure ℝ) :=
  {ν | ∀ i, |pair ν (f i) - pair ξ (fun x => Real.exp (A x) * f i x)| < ε}

theorem zoomFinalEvent_meas {m : ℕ} {f : Fin m → ℝ → ℝ} {b : ℝ}
    (A : ℝ → ℝ) (ξ : FiniteMeasure ℝ) (ε : ℝ) (hb : 0 ≤ b)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (henv : ∀ i x, |f i x| + |deriv (f i) x| + |deriv (deriv (f i)) x| ≤
      b * heatKernel (32/3) x) :
    MeasurableSet (zoomFinalEvent A ξ f ε) := by
  have hm : Measurable (fun ν : FiniteMeasure ℝ => (ν : Measure ℝ)) := measurable_subtypeVal
  have hp (i) : Measurable (fun ν : FiniteMeasure ℝ => pair ν (f i)) := by
    have hg := (hf i).continuous.measurable
    have hi (ν : FiniteMeasure ℝ) : Integrable (f i) (ν : Measure ℝ) := by
      apply Integrable.of_bound hg.aestronglyMeasurable (b * heatKernel (32/3) 0)
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans
          ((henv i x).trans (mul_le_mul_of_nonneg_left
            (heatKernel_le_at_zero (by norm_num) x) hb)))
    simp only [pair,integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi _)]
    exact ((Measure.measurable_lintegral hg.ennreal_ofReal).comp hm).ennreal_toReal.sub
      ((Measure.measurable_lintegral hg.neg.ennreal_ofReal).comp hm).ennreal_toReal
  rw [zoomFinalEvent,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt
    (continuous_abs.measurable.comp ((hp i).sub measurable_const)) measurable_const

/-- Transfer the uniform D = 32 bound to the same state kernel as in the free segment.
Only a separate witness for each nonzero start is needed. -/
theorem zoom_final_kernel_of_starts (a : Index) (hγ : 1/a.val ≤ γ ∧ γ < 1)
    (he : η ∈ Ioo (0:ℝ) 1) (hc : IsTest χ) (hc' : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (hp : ∀ i, IsTest (ψ i)) (hp' : ∀ i x, ψ i x ∈ Icc (0:ℝ) 1)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) (M₂ b : ℝ) (hb : 0 ≤ b) (m : ℕ)
    (hε : 0 < ε)
    (hex : ∀ ξ : FiniteMeasure ℝ, ξ ≠ 0 →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : Paths.Process Ω), zoomJump a γ P ξ X)
    (hz : ∀ t : ℝ≥0, jumpKernel.{0} (b := a) hγ t 0 = Measure.dirac 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, δ < 1 ∧
      ∃ p : ℝ, 0 < p ∧ ∀ ξ ∈ freeTarget ψ d M₂, ∀ f : Fin m → ℝ → ℝ,
        (∀ i, ContDiff ℝ ∞ (f i)) →
        (∀ i x, |f i x| + |deriv (f i) x| + |deriv (deriv (f i)) x| ≤
          b * heatKernel (32/3) x) →
        let E := zoomFinalEvent (zoomFinalA η χ ψ d ξ) ξ f ε
        MeasurableSet E ∧ p ≤ (jumpKernel.{0} (b := a) hγ δ.toNNReal ξ).real E := by
  obtain ⟨S,K,L,hS,_,hL,hA⟩ := zoom_final_log_control he hc hc' hp hp'
  obtain ⟨δ₀,h₀,hs⟩ := start_spatial.{0} a hγ (Or.inl rfl) hS K b L M₂ hb hL m hε
  refine ⟨δ₀,h₀,fun δ hδ => ?_⟩
  obtain ⟨ht,N,l,_,hl,hpδ,hu⟩ := hs δ hδ
  refine ⟨ht,_,hpδ,?_⟩
  intro ξ hξ f hf henv
  have hmeas := zoomFinalEvent_meas (zoomFinalA η χ ψ d ξ) ξ ε hb hf henv
  refine ⟨hmeas,?_⟩
  by_cases hzero : ξ = 0
  · subst ξ
    have hmem : 0 ∈ zoomFinalEvent (zoomFinalA η χ ψ d 0) 0 f ε := by
      simp [zoomFinalEvent,pair,FiniteMeasure.toMeasure_zero,hε]
    rw [hz,measureReal_def,Measure.dirac_apply' _ hmeas,indicator_of_mem hmem]
    simpa using lower_le_one a hδ.1 hl.1 N γ K S
  obtain ⟨Ω,mΩ,P,hP,X,F,hF,hr,D,u,h⟩ := hex ξ hzero
  obtain ⟨_,_,ha,hsup,hk,h₁,h₂⟩ := hA d hd ξ hξ.1
  have hlaw := hu (D := D) (u := u) _ f ha hsup hk h₁ h₂ hf henv hξ.2 h
  have hx : Measurable (X δ.toNNReal) := (h.1.paths.adapted _).mono (F.le _) le_rfl
  rw [← jump_from_state h,measureReal_def,Measure.map_apply hx hmeas]
  exact hlaw.trans (measureReal_mono fun _ hw => hw.1)

end Unified.Local16.Control
