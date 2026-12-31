import Unified.BetaInversion.Applicability
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace Unified.BetaInversion
open Set MeasureTheory Filter Function Polynomial
open scoped ENNReal NNReal Topology

theorem boundedEuler_of_contDiffOn {B : ℝ → ℝ}
    (hC : ContDiffOn ℝ 1 B (Ioi 0))
    (hB : ∃ M : ℝ, 0 ≤ M ∧ ∀ x > 0, ‖B x‖ ≤ M ∧ ‖x*deriv B x‖ ≤ M) :
    BoundedEulerC1 B := by
  refine ⟨hC.continuousOn, ?_, ?_, hB⟩
  · intro x hx
    exact (hC.differentiableOn (by norm_num) x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)
  · have hc := hC.continuousOn_fderiv_of_isOpen isOpen_Ioi (by norm_num)
    exact hc.clm_apply continuousOn_const

theorem T0_formula (p : ℝ) (B : ℝ → ℝ) (z : ℝ) :
    T0 p B z = (Real.Gamma (1-p))⁻¹ * ∫ y in Ioo 0 1, y^(p-1)*(1-y)^(-p)*B (z/y) := by
  simp only [T0,betaKernel,show 1-p-1 = -p by ring]

theorem flowWeight_formula {v s : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    flowWeight v s = (1-v+v*Real.exp s)^(-6:ℝ) := by
  unfold flowWeight
  rw [Real.rpow_neg (flow_denom_pos hv s).le, show (6:ℝ)=(6:ℕ) by norm_num, Real.rpow_natCast, inv_pow]

theorem beta_inversion_for_resolvent (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    (∀ (B : ℝ → ℝ), ContDiffOn ℝ 1 B (Ioi 0) →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ x > 0, ‖B x‖ ≤ M ∧ ‖x*deriv B x‖ ≤ M) →
      (∀ z > 0, T0 p (S0 p B) z = B z) ∧
      (∀ z > 0, IntegrableOn (fun y => (1-y)^(p-1) * (p*B (z/y)-(z/y)*deriv B (z/y))) (Ioo 0 1)) ∧
      PositiveBoundedMeasurable (S0 p B)) ∧
    (∀ (B : ℝ → ℝ), PositiveBoundedMeasurable B →
      (∀ z > 0, IntegrableOn (fun y => betaKernel p (1-p) y * B (z/y)) (Ioo 0 1)) ∧
      PositiveBoundedMeasurable (T0 p B)) ∧
    (∀ d Λ : ℝ, 0 < d → 0 < Λ → ∀ b : ℝ[X],
      PositiveBoundedMeasurable (omegaR p d Λ b) ∧
      (∀ z > 0, IntegrableOn (fun s => (weight p d s-1)*flowed (D b) (logistic d Λ z) s) (Ioi 0)) ∧
      (∀ z > 0, Real.Gamma p*S0 p (omegaB d Λ b) z = omegaR p d Λ b z ∧
        T0 p (omegaR p d Λ b) z = Real.Gamma p*omegaB d Λ b z)) := by
  refine ⟨?_,?_,?_⟩
  · intro B hC hB
    exact ⟨fun z hz => T0_S0 hp hp1 hz (boundedEuler_of_contDiffOn hC hB),
      S0_applies_boundedEulerC1 hp (boundedEuler_of_contDiffOn hC hB)⟩
  · intro B hB
    exact T0_applies_bounded_measurable hp hp1 hB
  · intro d Λ hd hΛ b
    exact ⟨omegaR_positiveBounded hp hp1 hd hΛ b,
      fun z hz => weight_sub_flow_integrable hp hp1 hd (logistic_range hΛ hz) (D b),
      fun z hz => ⟨S0_omegaB hp hp1 hd hΛ hz b,T0_omegaR hp hp1 hd hΛ hz b⟩⟩

#print axioms beta_inversion_for_resolvent
end Unified.BetaInversion
