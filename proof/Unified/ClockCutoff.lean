import Unified.ClockOne
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.CompMul

open MeasureTheory Set Filter Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Clock

/-- Scale a fixed smooth bump by R+1, so every natural index is valid. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

def test (R : ℕ) (y : ℝ) := bump (((R:ℝ)+1)⁻¹ * y)

open scoped ContDiff in
theorem test_smooth (R : ℕ) : ContDiff ℝ ∞ (test R) ∧ HasCompactSupport (test R) := by
  refine ⟨bump.contDiff.comp (contDiff_const.mul contDiff_id), ?_⟩
  have hs := bump.hasCompactSupport.comp_smul (G₀ := ℝ) (c := ((R:ℝ)+1)⁻¹) (by positivity)
  unfold test
  simpa only [test, smul_eq_mul] using hs

theorem test_nonneg (R : ℕ) (y : ℝ) : 0 ≤ test R y := bump.nonneg

theorem test_core {R : ℕ} {y : ℝ} (hy : |y| ≤ R) : test R y = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by positivity :
    0 < ((R:ℝ)+1)⁻¹)]
  change _ ≤ (1 : ℝ)
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

theorem test_second_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (y : ℝ),
    ‖deriv (deriv (test R)) y‖ ≤ C / ((R : ℝ)+1)^2 := by
  obtain ⟨C,hC,hb⟩ := bump.hasCompactSupport.exists_bound_iteratedFDeriv bump.contDiff 2
  refine ⟨C,hC,fun R y => ?_⟩
  let k := ((R : ℝ)+1)⁻¹
  have hk : 0 < k := by unfold k; positivity
  have h : deriv (test R) = fun x => k * deriv bump (k*x) :=
    funext (deriv_comp_mul_left k bump)
  have he : ‖deriv (deriv bump) (k*y)‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, show 2 = 1+1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_zero] using hb 2 le_rfl (k*y)
  rw [h, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, norm_mul, norm_mul,
    Real.norm_of_nonneg hk.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hk.le) hk.le).trans_eq ?_
  unfold k
  rw [div_eq_mul_inv, ← inv_pow]
  ring

abbrev Trajectory := ℝ≥0 → FiniteMeasure ℝ

/-- First crossing of the open upper half-line, capped at T. -/
def massStop (Y : Trajectory) (T : ℝ≥0) (L : ℕ) : ℝ≥0 :=
  sInf {t : ℝ≥0 | t = T ∨ (L:ℝ) < (Y t).mass}

variable {Y : Trajectory} {T S : ℝ≥0} {L : ℕ}

theorem massStop_le (Y : Trajectory) (T : ℝ≥0) (L : ℕ) : massStop Y T L ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Or.inl rfl)

theorem massStop_eq (hb : Below Y T L) : massStop Y T L = T := by
  apply le_antisymm (massStop_le _ _ _)
  refine le_csInf ⟨T, Or.inl rfl⟩ ?_
  intro t ht
  by_contra! h
  exact ht.elim (fun e => h.ne e) (fun hlt => (hb t ⟨bot_le,h.le⟩).not_ge hlt.le)

theorem left_mass_le (hy : IsCadlag Y) (hs : 0 < S) (hS : S ≤ massStop Y T L) :
    ((Y.leftLim S).mass : ℝ) ≤ L := by
  have : (𝓝[<] S).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  apply le_of_tendsto (((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp
    (hy.tendsto_nhdsLT_leftLim S))
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply le_of_not_gt
  intro h
  exact (show t < S from ht).not_ge (hS.trans (csInf_le (OrderBot.bddBelow _) (Or.inr h)))

def laplace (R : ℕ) (μ : FiniteMeasure ℝ) : ℝ :=
  exp (-(∫ y, test R y ∂(μ : Measure ℝ)))

theorem laplace_le_one (R : ℕ) (μ : FiniteMeasure ℝ) : laplace R μ ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg (test_nonneg R)))

theorem pairing_bound {g : ℝ → ℝ} {B : ℝ} (hg : ∀ y, ‖g y‖ ≤ B) (μ : FiniteMeasure ℝ) :
    ‖∫ y, g y ∂(μ : Measure ℝ)‖ ≤ B * (μ.mass : ℝ) := by
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ hg)).trans_eq ?_
  rw [Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]

theorem laplace_lower (R : ℕ) (μ : FiniteMeasure ℝ) (h : (μ.mass : ℝ) ≤ L) :
    exp (-(L:ℝ)) ≤ laplace R μ := by
  apply exp_le_exp.mpr
  apply neg_le_neg
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  have htest : ∀ y, ‖test R y‖ ≤ 1 := fun y => by
    rw [Real.norm_of_nonneg (test_nonneg R y)]
    exact bump.le_one
  exact (pairing_bound htest μ).trans (by simpa using h)

/-- The heat term enters the exponential formula with a minus sign. -/
def heatCost (Y : Trajectory) (R : ℕ) (S : ℝ≥0) : ℝ :=
  ∫ s in Ioc (0 : ℝ) (S : ℝ), (1/2:ℝ) * laplace R (Y.leftLim s.toNNReal) *
    (∫ y, deriv (deriv (test R)) y ∂FiniteMeasure.toMeasure (Y.leftLim s.toNNReal))

theorem heatCost_le (hy : IsCadlag Y) (hS : S ≤ massStop Y T L) {C : ℝ}
    (hC : 0 ≤ C) {R : ℕ} (hb : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C / ((R:ℝ)+1)^2) :
    heatCost Y R S ≤ 1/2 * (C / ((R:ℝ)+1)^2 * L) * (T:ℝ) := by
  unfold heatCost
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top ?_).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 1/2 * (C / ((R:ℝ)+1)^2 * L)))
  swap
  · rw [Real.volume_real_Ioc_of_le (show (0:ℝ) ≤ S from S.2), sub_zero]
    exact NNReal.coe_le_coe.mpr (hS.trans (massStop_le _ _ _))
  intro s hs
  have hmass := left_mass_le hy (Real.toNNReal_pos.mpr hs.1)
    ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hS)
  rw [mul_assoc, norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    Real.norm_of_nonneg (show 0 ≤ laplace R (Y.leftLim s.toNNReal) from (exp_pos _).le)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (mul_le_of_le_one_left (norm_nonneg _) (laplace_le_one _ _)).trans
    ((pairing_bound hb _).trans (mul_le_mul_of_nonneg_left hmass (by positivity)))

end Unified.Clock
