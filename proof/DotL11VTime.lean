import DotL11CommonDynamic
import DotL11CommonDrift

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 30000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt
open Unified.Gaussian
variable {φ ψ : Mild.Family} {C : ℝ} {t : ℝ≥0} {s : ℝ}
    {f q : ℕ → Shape} {G : Mild.Test → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}

theorem V_envelope (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (hs : δ ≤ s) (R y : ℝ) : ‖V K e R s y‖ ≤ K*δ^(-e) := by
  have hp := hd.trans_le hs
  rw [Real.norm_of_nonneg (V_pos hk hp).le]
  refine ((profile_test hk hp).bound y).trans ?_
  rw [Real.rpow_neg hp.le,Real.rpow_neg hd.le]
  apply mul_le_mul_of_nonneg_left _ hk.le
  simpa only [one_div] using one_div_le_one_div_of_le
    (show 0 < δ^e by positivity) (Real.rpow_le_rpow hd.le hs he.le)

def dBound (K e δ : ℝ) := ((e+1)/δ) * (K*δ^(-e))

theorem Vs_envelope (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (hs : δ ≤ s) (R y : ℝ) : ‖Vs K e R s y‖ ≤ dBound K e δ := by
  have hp := hd.trans_le hs
  let z := square R y / (4*s)
  have hz : 0 ≤ z := by unfold z square; positivity
  have hz' : z * Real.exp (-z) ≤ 1 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
    linarith [Real.add_one_le_exp z]
  have hem : K*s^(-e) ≤ K*δ^(-e) := by
    rw [Real.rpow_neg hp.le,Real.rpow_neg hd.le]
    apply mul_le_mul_of_nonneg_left _ hk.le
    simpa only [one_div] using one_div_le_one_div_of_le
      (show 0 < δ^e by positivity) (Real.rpow_le_rpow hd.le hs he.le)
  have hb : ‖-e / s + square R y / (4*s^2)‖ ≤ (e+z)/s := by
    have hq : square R y / (4*s^2) = z/s := by unfold z; field_simp
    rw [hq,← add_div,Real.norm_eq_abs,abs_div,abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    rw [abs_le]
    constructor <;> linarith
  rw [Vs,norm_mul,Real.norm_of_nonneg (V_pos hk hp).le]
  refine (mul_le_mul_of_nonneg_right hb (V_pos hk hp).le).trans ?_
  have hv : V K e R s y = K*s^(-e)*Real.exp (-z) := by rw [V,neg_div]
  rw [hv,←mul_assoc,mul_right_comm,div_mul_eq_mul_div,add_mul]
  have hu := add_le_add (mul_le_of_le_one_right he.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))) hz'
  exact mul_le_mul ((div_le_div_of_nonneg_right hu hp.le).trans
    (div_le_div_of_nonneg_left (by positivity) hd hs)) hem (by positivity) (by positivity)

theorem V_time_lipschitz (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    {v : ℝ} (hs : δ ≤ s) (hv : δ ≤ v) (R y : ℝ) :
    ‖V K e R v y - V K e R s y‖ ≤ dBound K e δ * ‖v-s‖ := by
  let p := fun x => V K e R x y
  have der (x : ℝ) (hx : x ∈ Ici δ) : HasDerivAt p (Vs K e R x y) x :=
    time_deriv (hd.trans_le hx)
  exact (convex_Ici δ).norm_image_sub_le_of_norm_deriv_le (f:=p)
    (fun x hx => (der x hx).differentiableAt)
    (fun x hx => by rw [(der x hx).deriv]; exact Vs_envelope hk he hd hx R y) hs hv

theorem V_right (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    {Y : Clock.Trajectory} (hy : IsCadlag Y) (ht : t < T) :
    ContinuousWithinAt (fun r : ℝ≥0 => pair (Y r) (V K e R ((T:ℝ)+δ-r))) (Ioi t) t := by
  let b := (T:ℝ)+δ
  have ht' : δ ≤ b-t := by unfold b; linarith only [NNReal.coe_le_coe.mpr ht.le]
  have hc (z : ℝ) : Continuous (V K e R z) := by unfold V square; fun_prop
  have hp := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le (K*δ^(-e))
    (hc (b-t)) (V_envelope hk he hd ht' R) (hy.isRightContinuous t).tendsto
  have hm := ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp
    (hy.isRightContinuous t).tendsto
  have hw : Tendsto (fun x : ℝ≥0 => b-x) (𝓝[>] t) (𝓝 (b-t)) :=
    (continuous_const.sub NNReal.continuous_coe).continuousWithinAt
  have hh := (((hw.sub_const (b-t)).norm).const_mul (dBound K e δ)).mul hm
  rw [sub_self,norm_zero,mul_zero,zero_mul] at hh
  have hdiff : Tendsto (fun r : ℝ≥0 =>
      pair (Y r) (V K e R (b-r)) - pair (Y r) (V K e R (b-t))) (𝓝[>] t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with r hr
    have hr' : δ ≤ b-r := by
      unfold b
      linarith only [NNReal.coe_le_coe.mpr (show r < T from hr).le]
    have hi (z) (hz : δ ≤ z) : Integrable (V K e R z) (Y r : Measure ℝ) :=
      (profile_test hk (hd.trans_le hz)).int _
    unfold pair
    rw [← integral_sub (hi _ hr') (hi _ ht')]
    exact Clock.pairing_bound (g:=fun y => V K e R (b-r) y - V K e R (b-t) y)
      (V_time_lipschitz hk he hd ht' hr' R) _
  simpa only [sub_add_cancel,zero_add,pair,ContinuousWithinAt] using hdiff.add hp

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
