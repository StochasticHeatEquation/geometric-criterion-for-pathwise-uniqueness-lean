import DotStopEnergy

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

def factor (α K e δ : ℝ) : ℝ :=
  (e/δ + 1/(4*δ) + 1/(2*δ)) * (K*δ^(-e)) + (K*δ^(-e))^α

theorem factor_pos (α : ℝ) (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) :
    0 < factor α K e δ := by
  unfold factor
  positivity

theorem drift_dom (ok : RootAux.Admissible α γ) (r : Regularization α)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) {s : ℝ} (hs : δ ≤ s)
    (R : ℝ) (u : ℝ → ℝ) (x : ℝ) (hu : 0 ≤ u x) :
    ‖drift r.D r.ξ α γ K e R s u x‖ ≤ factor α K e δ * (u x + (u x)^2) := by
  have hp := hd.trans_le hs
  have ha := zero_lt_one.trans ok.lower
  have hv : K*s^(-e) ≤ K*δ^(-e) := by
    rw [Real.rpow_neg hp.le,Real.rpow_neg hd.le]
    apply mul_le_mul_of_nonneg_left _ hk.le
    simpa only [one_div] using one_div_le_one_div_of_le
      (show 0 < δ^e by positivity) (Real.rpow_le_rpow hd.le hs he.le)
  have hb : (e/s + 1/(4*s) + 1/(2*s)) ≤ e/δ + 1/(4*δ) + 1/(2*δ) := by
    exact add_le_add (add_le_add (div_le_div_of_nonneg_left he.le hd hs)
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)))
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  have hc := (heat_abs_bound hk he hp R x).trans
    (mul_le_mul hb hv (by positivity) (by positivity))
  have hk' : (V K e R s x)^α ≤ (K*δ^(-e))^α :=
    Real.rpow_le_rpow (V_pos hk hp).le (((profile_test hk hp).bound x).trans hv) ha.le
  have hA := active_power_majorant ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩ r x hu
  have hA' := Real.rpow_nonneg (active_nn r.D r.positive ok.pos x (u x)) α
  rw [drift,factor,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hu,Real.norm_of_nonneg hA',
    Real.norm_of_nonneg (Real.rpow_nonneg (V_pos hk hp).le α)]
  apply add_le_add
  · rw [mul_comm (u x)]
    exact mul_le_mul hc (le_add_of_nonneg_right (sq_nonneg _)) hu (by positivity)
  · rw [mul_comm ((K*δ^(-e))^α)]
    exact mul_le_mul hA hk' (Real.rpow_nonneg (V_pos hk hp).le _) (by positivity)

omit m in
theorem spatial_cost (ok : RootAux.Admissible α γ) (r : Regularization α)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) {s : ℝ} (hs : δ ≤ s)
    (R : ℝ) (a : Paths.Field Ω) (ω : Ω) (v : ℝ) :
    ‖∫ x, drift r.D r.ξ α γ K e R s (fun y => (a v.toNNReal ω y : ℝ)) x‖ₑ ≤
      ENNReal.ofReal (factor α K e δ) * costSlice a ω v := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [costSlice,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (drift_dom ok r hk he hd hs R
    (fun y => (a v.toNNReal ω y : ℝ)) x (NNReal.coe_nonneg _))).trans ?_
  rw [ENNReal.ofReal_mul (factor_pos α hk he hd).le]
  simp only [costField,← NNReal.coe_pow,← NNReal.coe_add,ENNReal.ofReal_coe_nnreal,le_refl]

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
