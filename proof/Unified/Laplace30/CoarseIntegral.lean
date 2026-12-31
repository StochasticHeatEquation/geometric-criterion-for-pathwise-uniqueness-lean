import Unified.Laplace30.Coarse
import Unified.Laplace30.CoarseDrift
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Integrating the negative drift with the actual active interval.
The final passage uses bounded localization; no claim that the weak
equation has already supplied the sequence of stopped exponentials. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
namespace Unified.Laplace30.Coarse

variable {K e R ξ α γ d η δ s v : ℝ} {D : Set ℝ}

def drift (D : Set ℝ) (ξ α γ K e R s : ℝ) (u : ℝ → ℝ) (y : ℝ) :=
  u y * heat K e R s y + (active D ξ γ y (u y))^α * (V K e R s y)^α

theorem space_debt (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2)
    (hl : 1/α ≤ γ) (hg' : γ < 1) (hK : 0 < K)
    (hd : d = α-α*γ) (he : e*d = 2) (he0 : 0 < e)
    (hKe : 3 * 2^α * e ≤ (K * exp (-2*e))^d)
    (hs : 0 < s) (hs' : s ≤ 3) (hR : 0 < R)
    (hD : Icc (-(R+Real.sqrt (24*e))) (R+Real.sqrt (24*e)) ⊆ D)
    {u : ℝ → ℝ} (hu : ∀ᵐ y, 0 ≤ u y)
    (hi : Integrable (drift D ξ α γ K e R s u)) :
    -(2*(R+Real.sqrt (24*e))*debt K e ξ γ s) ≤
      ∫ y, drift D ξ α γ K e R s u y := by
  let S := R+Real.sqrt (24*e)
  let A := Icc (-S) S
  have hp : 0 < S := by unfold S; positivity
  have hm : MeasurableSet A := measurableSet_Icc
  have hh : Integrable (A.indicator (fun _ => -debt K e ξ γ s)) volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (by unfold A; exact measure_Icc_lt_top.ne))
  have ho : A.indicator (fun _ => -debt K e ξ γ s) ≤ᵐ[volume] drift D ξ α γ K e R s u := by
    filter_upwards [hu] with y hy
    by_cases h : y ∈ A
    · rw [indicator_of_mem h]
      exact drift_inner hξ ha ha' hl hg' hK hd he hKe hs hs' (hD h) hy
    · rw [indicator_of_notMem h]
      have ha0 : 0 < α := by linarith
      have hg : 0 < γ := lt_of_lt_of_le (by positivity : 0 < 1/α) hl
      exact drift_outside D hξ hg hK he0 hs hs' (le_of_not_ge (fun h' => h (abs_le.mp h'))) hy
  refine le_trans ?_ (integral_mono_ae hh hi ho)
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul]
  change -(2*S*debt K e ξ γ s) ≤ volume.real (Icc (-S) S) * -debt K e ξ γ s
  rw [Real.volume_real_Icc_of_le (by linarith : -S ≤ S)]
  exact le_of_eq (by ring)

def account (K e ξ γ s : ℝ) := e*s - ((2:ℝ)^γ⁻¹*ξ*K) * s^(-e)

theorem account_deriv (hs : 0 < s) :
    HasDerivAt (account K e ξ γ) (debt K e ξ γ s) s := by
  have h := ((hasDerivAt_id' s).const_mul e).sub
    (((hasDerivAt_id' s).rpow_const (p := -e) (Or.inl hs.ne')).const_mul
      ((2:ℝ)^γ⁻¹*ξ*K))
  convert h using 1
  · rfl
  unfold debt
  rw [Real.rpow_sub_one hs.ne']
  field_simp <;> ring

theorem time_debt (hK : 0 < K) (he : 0 < e)
    (hξ : 0 < ξ) (hξη : ξ ≤ η) (hδ : 0 < δ) (hη : δ^e = η)
    (hv : 0 ≤ v) (hv' : v ≤ 2) (γ : ℝ) :
    IntegrableOn (debt K e ξ γ) (Ioc δ (v+δ)) ∧
      (∫ s in Ioc δ (v+δ), debt K e ξ γ s) ≤ 2*e + (2:ℝ)^γ⁻¹ * K := by
  have hs : 0 < v+δ := add_pos_of_nonneg_of_pos hv hδ
  have hl : δ ≤ v+δ := le_add_of_nonneg_left hv
  have hc : ContinuousOn (account K e ξ γ) (Icc δ (v+δ)) :=
    fun s h => (account_deriv (hδ.trans_le h.1)).continuousAt.continuousWithinAt
  have hd : ∀ s ∈ Ioo δ (v+δ), HasDerivAt (account K e ξ γ) (debt K e ξ γ s) s :=
    fun s h => account_deriv (hδ.trans h.1)
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd (by
    intro s h
    have : 0 < s := hδ.trans h.1
    unfold debt
    positivity)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr hi)
  rw [intervalIntegral.integral_of_le hl] at eq
  refine ⟨hi,eq.trans_le ?_⟩
  have hη0 := hξ.trans_le hξη
  have hcost : (2:ℝ)^γ⁻¹ * ξ * K * δ^(-e) ≤ (2:ℝ)^γ⁻¹ * K := by
    rw [Real.rpow_neg hδ.le,hη,← div_eq_mul_inv,div_le_iff₀ hη0,mul_right_comm]
    exact mul_le_mul_of_nonneg_left hξη (by positivity)
  have hlast : 0 ≤ (2:ℝ)^γ⁻¹ * ξ * K * (v+δ)^(-e) := by positivity
  unfold account
  nlinarith [mul_le_mul_of_nonneg_left hv' he.le]

theorem remove_stops {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A c : ℝ} {g : Ω → ℝ} {stop : ℕ → Ω → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (stop n) P)
    (hb : ∀ n, ∀ᵐ ω ∂P, ‖stop n ω‖ ≤ exp c)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => stop n ω) atTop (𝓝 (exp c * g ω)))
    (hi : ∀ n, exp (-A) ≤ ∫ ω, stop n ω ∂P) :
    exp (-(A+c)) ≤ ∫ ω, g ω ∂P := by
  have hlim := tendsto_integral_of_dominated_convergence (fun _ => exp c)
    hm (integrable_const _) hb ht
  have he := ge_of_tendsto' hlim hi
  rw [integral_const_mul] at he
  rw [show -(A+c) = -A - c by ring,Real.exp_sub,div_le_iff₀ (exp_pos c),mul_comm]
  exact he

end Unified.Laplace30.Coarse
