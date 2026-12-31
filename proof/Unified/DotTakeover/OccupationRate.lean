import Unified.DotTakeover.OccupationSeries
noncomputable section
open MeasureTheory Set Filter Finset ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation

theorem tau_le_u {u : ℝ} (hu : 0 ≤ u) : tau u ≤ u := by
  unfold tau
  have hL : 1 ≤ bigL u := by simp [bigL,abs_nonneg]
  apply (div_le_iff₀ (pow_pos (L_pos u) 2)).mpr
  nlinarith [mul_nonneg hu (sub_nonneg.mpr hL),mul_nonneg hu (sq_nonneg (bigL u-1))]

theorem occupation_tail_rate {a b M : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hM : 0 < M) :
    ∃ C ≥ 0, ∀ {u : ℝ}, 0 < u → u ≤ 1 → ∀ {J : ℕ} {Δ q R0 : ℝ},
      Δ = (u^b)^(1/a) → (J:ℝ)*Δ ≤ tau u → q=R0*Real.sqrt u/4 → 8≤R0 →
      (J:ℝ)*(2*Real.exp (-(q^2)/(4*tau u))) ≤ C*u^M := by
  have hB : 0 ≤ b/a := div_nonneg hb (by linarith)
  obtain ⟨C,hC,hbound⟩ := superpoly_tail (c:=1) (M:=M+b/a) (by norm_num) (by linarith)
  refine ⟨2*C,by positivity,?_⟩
  intro u hu hu' J Δ q R0 hΔ hJ hq hR
  have hΔ' : Δ = u^(b/a) := by rw [hΔ,← Real.rpow_mul hu.le]; congr 1; ring
  have hΔp : 0 < Δ := hΔ'.symm ▸ Real.rpow_pos_of_pos hu _
  have hτ := tau_pos hu
  have hJ' : (J:ℝ) ≤ u^(-(b/a)) := by
    have hj : (J:ℝ)*Δ ≤ 1 := hJ.trans ((tau_le_u hu.le).trans hu')
    have h := (le_div_iff₀ hΔp).mpr hj
    rw [hΔ',one_div,← Real.rpow_neg hu.le] at h
    exact h
  have hq' : q^2 ≥ 4*u := by
    rw [hq,div_pow,mul_pow,Real.sq_sqrt hu.le]
    have hR' : 64 ≤ R0^2 := by nlinarith [sq_nonneg (R0-8)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR') hu.le]
  have he : Real.exp (-(q^2)/(4*tau u)) ≤ Real.exp (-(1:ℝ)*u/tau u) := by
    apply Real.exp_le_exp.mpr
    rw [show -q^2/(4*tau u) = -(q^2/4)/tau u by ring,neg_mul,one_mul]
    exact div_le_div_of_nonneg_right (by linarith [hq']) hτ.le
  calc
    _ ≤ u^(-(b/a))*(2*Real.exp (-(1:ℝ)*u/tau u)) :=
      mul_le_mul hJ' (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity) (Real.rpow_nonneg hu.le _)
    _ ≤ u^(-(b/a))*(2*(C*u^(M+b/a))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound u hu hu') (by norm_num)) (Real.rpow_nonneg hu.le _)
    _ = _ := by
      rw [show u^(-(b/a))*(2*(C*u^(M+b/a))) = 2*C*(u^(-(b/a))*u^(M+b/a)) by ring,
        ← Real.rpow_add hu,show -(b/a)+(M+b/a)=M by ring]

theorem residual_tendsto (J : ℕ) (η C1 : ℝ) (e m ζ : ℕ → ℝ)
    (he : Tendsto (fun n => e n/m n) atTop (𝓝 0))
    (hζ : Tendsto ζ atTop (𝓝 0)) :
    Tendsto (fun n => (J:ℝ)^2*(Real.exp (C1+1)*η*e n*(m n)⁻¹+ζ n)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=((J:ℝ)^2))).mul
    (((tendsto_const_nhds (x:=Real.exp (C1+1)*η)).mul he).add hζ)
  have hh : (fun n => (J:ℝ)^2*(Real.exp (C1+1)*η*e n*(m n)⁻¹+ζ n)) = (fun n => (J:ℝ)^2*((Real.exp (C1+1)*η)*(e n/m n)+ζ n)) := by ext n; rw [div_eq_mul_inv]; ring
  rw [hh]
  simpa only [mul_zero,zero_add] using h

theorem occupation_sequence (J : ℕ) (hJ : 0<J) {C1 C R U : ℝ}
    (hC : 0 ≤ C) (hU : (J:ℝ)*R ≤ U)
    (A W e m ζ : ℕ → ℝ) (η : ℝ) (hW : ∀ n, 0 ≤ W n)
    (he : Tendsto (fun n => e n/m n) atTop (𝓝 0))
    (hζ : Tendsto ζ atTop (𝓝 0))
    (hgrid : ∀ n, A n ≤ (1+Real.exp (C1+1)*C*(1+Real.log J))*W n+
      J*R+(J:ℝ)^2*(Real.exp (C1+1)*η*e n*(m n)⁻¹+ζ n)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n, A n ≤ (1+Real.exp (C1+1)*C)*(1+Real.log J)*W n+U+ε n := by
  let ε := fun n => (J:ℝ)^2*(Real.exp (C1+1)*η*e n*(m n)⁻¹+ζ n)
  refine ⟨ε,residual_tendsto J η C1 e m ζ he hζ,fun n => ?_⟩
  have hl : 0 ≤ Real.log (J:ℝ) := Real.log_nonneg (by exact_mod_cast hJ)
  have hh : (1+Real.exp (C1+1)*C*(1+Real.log J))*W n ≤
      (1+Real.exp (C1+1)*C)*(1+Real.log J)*W n :=
    mul_le_mul_of_nonneg_right (by linarith only [hl]) (hW n)
  exact (hgrid n).trans (add_le_add (add_le_add hh hU) le_rfl)

end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.occupation_tail_rate
#print axioms Unified.DotTakeover.Occupation.residual_tendsto
#print axioms Unified.DotTakeover.Occupation.occupation_sequence

