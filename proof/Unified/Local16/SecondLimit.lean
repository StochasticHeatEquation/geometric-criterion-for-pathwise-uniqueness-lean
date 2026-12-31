import Unified.Local16.DampedTransfer

/-! A conditional exponential estimate implies a sharp weak second
moment bound. Fatou only uses integrability of the first moments. -/
open MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
  {X K : Ω → ℝ} {a : Index} {η : ℝ}

theorem remainder_bound (hx : Integrable X Q) (hk : Integrable K Q)
    (h₀ : (∫ ω, X ω ∂Q) = 0)
    (h : (∫⁻ ω, ENNReal.ofReal (exp (-damped a η (X ω) (K ω))) ∂Q) ≤ Q univ) :
    let D := fun ω => damped a η (X ω) (K ω)
    Integrable (fun ω => psi (D ω)) Q ∧
    (∫ ω, psi (D ω) ∂Q) ≤ η^2/2 * (c₂ a * ∫ ω, K ω ∂Q) := by
  intro D
  have hd : Integrable D Q := (hx.const_mul η).add (hk.const_mul _)
  have hm : AEStronglyMeasurable (fun ω => exp (-D ω)) Q :=
    hd.aemeasurable.neg.exp.aestronglyMeasurable
  have hi : Integrable (fun ω => exp (-D ω)) Q := by
    refine ⟨hm,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_of_nonneg (exp_pos _).le]
    exact h.trans_lt (measure_lt_top Q univ)
  have he : (∫ ω, exp (-D ω) ∂Q) ≤ (Q univ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (exp_pos _).le) hm]
    exact ENNReal.toReal_mono (measure_ne_top Q univ) h
  have he' : (∫ ω, D ω ∂Q) = η^2/2 * (c₂ a * ∫ ω, K ω ∂Q) := by
    unfold D damped
    rw [integral_add (hx.const_mul _) (hk.const_mul _),integral_const_mul,
      integral_const_mul,h₀,mul_zero,zero_add,mul_assoc]
  refine ⟨(hi.sub (integrable_const 1)).add hd,?_⟩
  unfold psi
  have hsub : Integrable (fun ω => exp (-D ω) - 1) Q := hi.sub (integrable_const 1)
  rw [integral_add hsub hd,integral_sub hi (integrable_const 1),
    integral_const,smul_eq_mul,mul_one,measureReal_def,he']
  exact add_le_of_nonpos_left (sub_nonpos.mpr he)

def sqApprox (a : Index) (η x k : ℝ) :=
  (x + η/2*c₂ a*k)^2 * exp (-|damped a η x k|)

theorem approx_le (a : Index) (hη : 0 < η) (x k : ℝ) :
    sqApprox a η x k ≤ 2/η^2 * psi (damped a η x k) := by
  have h := mul_le_mul_of_nonneg_left (psi_half_lower (damped a η x k))
    (show 0 ≤ 2/η^2 by positivity)
  refine le_trans (le_of_eq ?_) h
  unfold sqApprox
  rw [show damped a η x k = η * (x + η/2*c₂ a*k) by unfold damped; ring]
  field_simp

theorem approx_mean (hx : Integrable X Q) (hk : Integrable K Q)
    (h₀ : (∫ ω, X ω ∂Q) = 0) (hη : 0 < η)
    (h : (∫⁻ ω, ENNReal.ofReal (exp (-damped a η (X ω) (K ω))) ∂Q) ≤ Q univ) :
    (∫⁻ ω, ENNReal.ofReal (sqApprox a η (X ω) (K ω)) ∂Q) ≤
      ENNReal.ofReal (c₂ a * ∫ ω, K ω ∂Q) := by
  obtain ⟨hi,he⟩ := remainder_bound hx hk h₀ h
  let G := fun ω => 2/η^2 * psi (damped a η (X ω) (K ω))
  have hp : 0 ≤ 2/η^2 := by positivity
  have hn : 0 ≤ᵐ[Q] G := ae_of_all _ (fun _ => mul_nonneg hp (psi_nonneg _))
  refine le_trans (lintegral_mono (fun ω => ENNReal.ofReal_le_ofReal
    (approx_le a hη (X ω) (K ω)))) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) hn,integral_const_mul]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left he hp).trans_eq (by field_simp))

theorem second_limit (hx : Integrable X Q) (hk : Integrable K Q)
    (h₀ : (∫ ω, X ω ∂Q) = 0)
    (h : ∀ η : ℝ, 0 < η → η < 1 →
      (∫⁻ ω, ENNReal.ofReal (exp (-damped a η (X ω) (K ω))) ∂Q) ≤ Q univ) :
    MemLp X 2 Q ∧ (∫ ω, (X ω)^2 ∂Q) ≤ c₂ a * ∫ ω, K ω ∂Q := by
  let ε := fun n : ℕ => (1/2:ℝ)^(n+1)
  have he : Tendsto ε atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hp (n) : 0 < ε n := by unfold ε; positivity
  have hl (n) : ε n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  let V := fun n ω => ENNReal.ofReal (sqApprox a (ε n) (X ω) (K ω))
  have hV (n) : AEMeasurable (V n) Q := by
    have h₁ := hx.aemeasurable
    have h₂ := hk.aemeasurable
    unfold V sqApprox damped
    fun_prop
  have ht (ω) : Tendsto (fun n => V n ω) atTop (𝓝 (ENNReal.ofReal ((X ω)^2))) := by
    have hc : Continuous (fun u => sqApprox a u (X ω) (K ω)) := by
      unfold sqApprox damped
      fun_prop
    have hh : sqApprox a 0 (X ω) (K ω) = (X ω)^2 := by simp [sqApprox,damped]
    rw [← hh]
    exact ENNReal.tendsto_ofReal ((hc.tendsto 0).comp he)
  have hu (n) := approx_mean hx hk h₀ (hp n) (h _ (hp n) (hl n))
  have hb : (∫⁻ ω, ENNReal.ofReal ((X ω)^2) ∂Q) ≤
      ENNReal.ofReal (c₂ a * ∫ ω, K ω ∂Q) := by
    refine le_trans (lintegral_mono fun ω => (ht ω).liminf_eq.symm.le)
      ((lintegral_liminf_le' (u := atTop) hV).trans ((liminf_le_limsup).trans
        (limsup_le_of_le (h := Eventually.of_forall hu))))
  have hi : Integrable (fun ω => (X ω)^2) Q := by
    refine ⟨(hx.aemeasurable.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mpr hi,?_⟩
  have hn : 0 ≤ᵐ[Q] (fun ω => (X ω)^2) := ae_of_all _ fun _ => sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hb
  have hk' : 0 ≤ c₂ a * ∫ ω, K ω ∂Q := by
    obtain ⟨hi',he'⟩ := remainder_bound hx hk h₀ (h _ (hp 0) (hl 0))
    exact nonneg_of_mul_nonneg_right ((integral_nonneg fun _ => psi_nonneg _).trans he')
      (by have := hp 0; positivity)
  exact (ENNReal.ofReal_le_ofReal_iff hk').mp hb

end Unified.Local16
