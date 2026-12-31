import Unified.BetaInversion.Inversion
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Unified.BetaInversion
open Set MeasureTheory Filter Function Polynomial
open scoped ENNReal NNReal Topology

noncomputable def logistic (d Λ z : ℝ) := z^d / (Λ+z^d)
noncomputable def omega (v : ℝ) := (1-v)^6
noncomputable def omegaB (d Λ : ℝ) (b : ℝ[X]) (z : ℝ) := omega (logistic d Λ z) * b.eval (logistic d Λ z)
noncomputable def D (b : ℝ[X]) : ℝ[X] := X * (1-X) * b.derivative - C 6 * X * b
noncomputable def flow (v s : ℝ) := v*Real.exp s / (1-v+v*Real.exp s)
noncomputable def flowWeight (v s : ℝ) := (1-v+v*Real.exp s)⁻¹ ^ 6
noncomputable def flowed (b : ℝ[X]) (v s : ℝ) := flowWeight v s * b.eval (flow v s)

theorem logistic_range {d Λ z : ℝ} (hΛ : 0 < Λ) (hz : 0 < z) :
    logistic d Λ z ∈ Ioo (0:ℝ) 1 := by
  unfold logistic
  have h := Real.rpow_pos_of_pos hz d
  exact ⟨div_pos h (add_pos hΛ h), (div_lt_one (add_pos hΛ h)).2 (by linarith)⟩

theorem omegaB_deriv {d Λ z : ℝ} (hΛ : 0 < Λ) (hz : 0 < z) (b : ℝ[X]) :
    HasDerivAt (omegaB d Λ b) (d/z * omega (logistic d Λ z) * (D b).eval (logistic d Λ z)) z := by
  have hp : 0 < z^d := Real.rpow_pos_of_pos hz d
  have hr := Real.hasDerivAt_rpow_const (p:=d) (Or.inl hz.ne')
  have hq := hr.div (hr.const_add Λ) (add_pos hΛ hp).ne'
  have hq' : HasDerivAt (logistic d Λ) (d/z * logistic d Λ z * (1-logistic d Λ z)) z := by
    convert hq using 1
    · rfl
    unfold logistic
    have hh : z^(d-1) = z^d / z := by rw [Real.rpow_sub hz, Real.rpow_one]
    rw [hh]
    field_simp [hz.ne', (add_pos hΛ hp).ne']
  have ho := ((hasDerivAt_const z (1:ℝ)).sub hq').pow 6
  have hb := (b.hasDerivAt (logistic d Λ z)).comp z hq'
  convert ho.mul hb using 1
  · rfl
  · simp only [omega, D, eval_sub, eval_mul, eval_X, eval_one, eval_C, Nat.cast_ofNat]
    simp only [Pi.sub_apply,Pi.pow_apply,Function.comp_apply]
    ring

theorem omegaB_positiveBounded {d Λ : ℝ} (hΛ : 0 < Λ) (b : ℝ[X]) :
    BoundedEulerC1 (omegaB d Λ b) := by
  have hb : Continuous (fun v : ℝ => b.eval v) := b.continuous
  have hD : Continuous (fun v : ℝ => (D b).eval v) := (D b).continuous
  have hcont : ContinuousOn (logistic d Λ) (Ioi 0) := by
    intro z hz
    have hc := Real.continuousAt_rpow_const z d (Or.inl (mem_Ioi.mp hz).ne')
    exact (hc.div (continuousAt_const.add hc) (add_pos hΛ (Real.rpow_pos_of_pos hz d)).ne').continuousWithinAt
  have ho : Continuous (omega : ℝ → ℝ) := by unfold omega; fun_prop
  have h1 : ContinuousOn (omegaB d Λ b) (Ioi 0) :=
    (ho.comp_continuousOn hcont).mul (hb.comp_continuousOn hcont)
  have h2 : ∀ z > 0, DifferentiableAt ℝ (omegaB d Λ b) z := fun z hz => (omegaB_deriv hΛ hz b).differentiableAt
  refine ⟨h1,h2, ?_, ?_⟩
  · have h3 : ContinuousOn (fun z => d/z * omega (logistic d Λ z) * (D b).eval (logistic d Λ z)) (Ioi 0) :=
      ((continuousOn_const.div continuousOn_id (fun z hz => (mem_Ioi.mp hz).ne')).mul (ho.comp_continuousOn hcont)).mul (hD.comp_continuousOn hcont)
    apply h3.congr
    intro z hz
    exact (omegaB_deriv hΛ hz b).deriv
  · obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image hb.norm.continuousOn
    obtain ⟨N,hN⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image hD.norm.continuousOn
    refine ⟨max 0 M + ‖d‖ * max 0 N, by positivity, ?_⟩
    intro z hz
    have hv := logistic_range (d:=d) hΛ hz
    have hv' := Ioo_subset_Icc_self hv
    have hm := hM ⟨logistic d Λ z,hv',rfl⟩
    have hn := hN ⟨logistic d Λ z,hv',rfl⟩
    have how : 0 ≤ omega (logistic d Λ z) ∧ omega (logistic d Λ z) ≤ 1 := by
      unfold omega
      exact ⟨by positivity, pow_le_one₀ (by linarith [hv.2]) (by linarith [hv.1])⟩
    constructor
    · rw [omegaB,norm_mul, Real.norm_of_nonneg how.1]
      nlinarith [norm_nonneg (b.eval (logistic d Λ z)),mul_nonneg (norm_nonneg d) (le_max_left (0:ℝ) N), mul_le_mul_of_nonneg_right how.2 (norm_nonneg (b.eval (logistic d Λ z))), le_max_right 0 M]
    · rw [(omegaB_deriv hΛ hz b).deriv, show z * (d/z*omega (logistic d Λ z)*(D b).eval (logistic d Λ z)) = d*omega (logistic d Λ z)*(D b).eval (logistic d Λ z) by field_simp, norm_mul,norm_mul, Real.norm_of_nonneg how.1]
      have hle : ‖d‖ * omega (logistic d Λ z) * ‖(D b).eval (logistic d Λ z)‖ ≤ ‖d‖* max 0 N := by
        calc
          _ = ‖d‖ * (omega (logistic d Λ z) * ‖(D b).eval (logistic d Λ z)‖) := by ring
          _ ≤ ‖d‖ * max 0 N := by gcongr; nlinarith [mul_le_mul_of_nonneg_right how.2 (norm_nonneg ((D b).eval (logistic d Λ z))),le_max_right 0 N]
      linarith [le_max_left (0:ℝ) M]

end Unified.BetaInversion
