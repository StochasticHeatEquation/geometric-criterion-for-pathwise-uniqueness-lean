import DotL11Charge
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


open scoped RealInnerProductSpace

/-- A concrete global L² vector for the actual Laplace test. -/
theorem profile_L2 (K e R : ℝ) {u : ℝ} (hu : 0 < u) :
    MemLp (V K e R u) 2 volume := by
  have hc : Continuous (V K e R u) := by unfold V square; fun_prop
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  have hi := (integrable_exp_neg_mul_sq (show 0 < 1/(4*u) by positivity)).const_mul
    ((K*u^(-e))^2 * Real.exp (2*R^2/(4*u)))
  refine hi.mono' (hc.pow 2).aestronglyMeasurable ?_
  filter_upwards with y
  have hsq : y^2 ≤ 2*square R y + 2*R^2 := by
    have h₀ := le_max_left (|y|-R) (0:ℝ)
    have h₁ : |y| ≤ max (|y|-R) 0 + R := by linarith
    have h₂ := pow_le_pow_left₀ (abs_nonneg y) h₁ 2
    rw [sq_abs] at h₂
    unfold square
    nlinarith [sq_nonneg (max (|y|-R) 0 - R)]
  rw [Real.norm_of_nonneg (sq_nonneg _),V,mul_pow,pow_two (Real.exp _),← Real.exp_add,
    mul_assoc ((K*u^(-e))^2),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  field_simp
  linarith

def profileH (K e R u : ℝ) : RankSpace :=
  if h : 0 < u then (profile_L2 K e R h).toLp _ else 0

theorem profileH_ae (K e R : ℝ) {u : ℝ} (hu : 0 < u) :
    ⇑(profileH K e R u) =ᵐ[volume] V K e R u := by
  rw [profileH,dif_pos hu]
  exact (profile_L2 K e R hu).coeFn_toLp

/-- A left-endpoint value on the actual path. It only multiplies stopped noise. -/
def weight (K e R δ : ℝ) (T : ℝ≥0) (X : Paths.Process Ω) (t : ℝ≥0) (ω : Ω) :=
  -Unified.Laplace30.payoff (V K e R ((T:ℝ)+δ-t)) (X t ω)

variable {s t : ℝ≥0}

omit m in
theorem weight_le (hk : 0 < K) (hd : 0 < δ) (ht : t ≤ T) (ω : Ω) :
    |weight K e R δ T X t ω| ≤ 1 := by
  have hh : 0 < (T:ℝ)+δ-t := by linarith [NNReal.coe_le_coe.mpr ht]
  rw [weight,abs_neg,Unified.Laplace30.payoff,abs_of_pos (Real.exp_pos _)]
  exact (profile_test hk hh).payoff_le _

theorem weight_meas (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (hd : 0 < δ) (ht : t ≤ T) :
    Measurable[F t] (weight K e R δ T X t) := by
  have hh : 0 < (T:ℝ)+δ-t := by linarith [NNReal.coe_le_coe.mpr ht]
  exact ((profile_test (e:=e) (R:=R) hk hh).obs_meas.neg.exp.comp
    ((scheme_data sol).adapted t)).neg

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
