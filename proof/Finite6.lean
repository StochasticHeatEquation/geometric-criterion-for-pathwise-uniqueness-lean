import Branches6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable {h x : ℝ} {ρ : ℝ → ℝ}
theorem bounded_weight (hh : 0 < h) (x y : ℝ) :
    P.weight h x y ≤ h^(-(P.k+1/2))*φ := by
  unfold weight φ
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem dens_int (hh : 0 < h) (hz : 0 < z) (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hi : Integrable ρ) (hi2 : Integrable (fun y => ρ y ^ 2)) (x : ℝ) :
    Integrable (P.dens h x z ρ) ∧ Integrable (fun t => P.dens h x z ρ t ^ 2) := by
  have hc := P.cp
  let M := h^(-(P.k+1/2))*φ/z/√(P.c/h)
  have hi' : Integrable (fun t => M*ρ (P.invT h x t)) :=
    ((hi.comp_add_right x).comp_div (by positivity)).const_mul M
  have hi2' : Integrable (fun t => M^2*ρ (P.invT h x t)^2) :=
    ((hi2.comp_add_right x).comp_div (by positivity)).const_mul (M^2)
  have hM (t : ℝ) : P.dens h x z ρ t ≤ M*ρ (P.invT h x t) := by
    unfold dens M
    calc
      _ ≤ h^(-(P.k+1/2))*φ*ρ (P.invT h x t)/z/√(P.c/h) := by
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (P.bounded_weight hh x _) (hp _)) hz.le) (sqrt_nonneg _)
      _ = _ := by ring
  have hm := P.dens_m h x z hr
  refine ⟨hi'.mono' hm.aestronglyMeasurable (Eventually.of_forall ?_),
    hi2'.mono' (by fun_prop) (Eventually.of_forall ?_)⟩
  · intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (P.dens_p hh hz hp x t)]
    exact hM t
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_pow]
  exact pow_le_pow_left₀ (P.dens_p hh hz hp x t) (hM t) _

theorem finite_mu (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (hi : Integrable ρ) (hi2 : Integrable (fun y => ρ y ^ 2)) :
    IsFiniteMeasure (P.mu ρ) := by
  have hf : 0 < φ := by unfold φ;positivity
  have h : Integrable (fun t => ρ t * P.ζ ρ t) := by
    have hh : Integrable (fun t => ρ t + ρ t ^ 2 / φ) := hi.add (hi2.div_const φ)
    refine hh.mono' (by unfold ζ g;fun_prop) (Eventually.of_forall ?_)
    intro t
    have ht := hp t
    have he : g t ^ (1-P.β) ≤ 1 := by
      apply rpow_le_one (exp_pos _).le _ (by linarith [P.beta.2])
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
    have hu : (ρ t/φ)^P.β ≤ 1+ρ t/φ := by
      rcases le_total (ρ t/φ) 1 with e|e
      · exact (rpow_le_one (by positivity) e P.beta.1).trans (le_add_of_nonneg_right (by positivity))
      exact (rpow_le_rpow_of_exponent_le e (show P.β ≤ 1 by linarith [P.beta.2])).trans
        (by rw [rpow_one];linarith)
    have hg : 0 < g t := exp_pos _
    rw [Real.norm_eq_abs,ζ,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (by positivity) he).trans hu) ht).trans_eq (by ring)
  exact isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral
#print axioms dens_int
#print axioms finite_mu
end Gen.Par
