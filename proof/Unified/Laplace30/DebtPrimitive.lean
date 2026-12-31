import Unified.Laplace30.CoarseStop

/-! Primitive of the deterministic drift debt in reverse time. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

variable {K e ξ γ R δ η : ℝ} {T : ℝ≥0}

def primitive (K e R ξ γ s : ℝ) := span e R * account K e ξ γ s
def price (K e R ξ γ s : ℝ) := span e R * debt K e ξ γ s

theorem primitive_smooth (hδ : 0 < δ) :
    ContDiffOn ℝ 1 (primitive K e R ξ γ) (Icc δ ((T:ℝ)+δ)) := by
  have hg : ContDiffOn ℝ 1 (fun s : ℝ => s^(-e)) (Icc δ ((T:ℝ)+δ)) :=
    contDiffOn_id.rpow_const_of_ne (fun _ hs => (hδ.trans_le hs.1).ne')
  exact contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_id).sub
    (contDiffOn_const.mul hg))

theorem primitive_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (primitive K e R ξ γ) (price K e R ξ γ s) s :=
  (account_deriv hs).const_mul _

theorem charge_eq (hK : 0 < K) (he : 0 < e)
    (hξ : 0 < ξ) (hξη : ξ ≤ η) (hδ : 0 < δ) (hη : δ^e = η) (ht : (T:ℝ) ≤ 2) :
    primitive K e R ξ γ ((T:ℝ)+δ) - primitive K e R ξ γ δ =
      charge K e R ξ γ δ T T := by
  have hi := (time_debt hK he hξ hξη hδ hη T.coe_nonneg ht γ).1
  have hl : δ ≤ (T:ℝ)+δ := le_add_of_nonneg_left T.coe_nonneg
  have hc : ContinuousOn (account K e ξ γ) (Icc δ ((T:ℝ)+δ)) :=
    fun s hs => (account_deriv (hδ.trans_le hs.1)).continuousAt.continuousWithinAt
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl hc
    (fun _ hs => account_deriv (hδ.trans hs.1))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mpr hi)
  rw [intervalIntegral.integral_of_le hl] at eq
  rw [primitive,primitive,←mul_sub,charge,add_sub_cancel_left,eq]

end Unified.Laplace30.Coarse
