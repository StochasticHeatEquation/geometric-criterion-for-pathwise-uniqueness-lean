import DotStopCost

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

/-- The stop retains the terminal jump. Only the deterministic endpoint at
physical time zero can be discarded in this Lebesgue integral. -/
theorem rate_bound (ok : RootAux.Admissible α γ) (r : Regularization α)
    (h : Paths.PredictableField F.predictable a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (R : ℝ) (T : ℝ≥0) (X : Paths.Process Ω) (n : ℕ) (ω : Ω) :
    (∫⁻ s in Ioc δ ((T:ℝ)+δ), ‖stoppedRate r γ K e R δ T X a (cut a T n) s ω‖ₑ) ≤
      ENNReal.ofReal (factor α K e δ) * (n:ℝ≥0∞) := by
  let b := (T:ℝ)+δ
  let τ := cut a T n
  let J := Ioc (0:ℝ) (τ ω : ℝ)
  let f := J.indicator (costSlice a ω)
  have mj : MeasurableSet J := measurableSet_Ioc
  have mf : Measurable f := (slice_meas h ω).indicator mj
  have hc : (∫⁻ s : ℝ, f (b-s)) ≤ (n:ℝ≥0∞) := by
    have hh := ((volume : Measure ℝ).measurePreserving_sub_left b).lintegral_comp mf
    refine hh.le.trans ?_
    rw [show f = J.indicator (costSlice a ω) from rfl,lintegral_indicator mj]
    exact cut_bound h T n ω
  refine le_trans ?_ (mul_le_mul_right hc _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioc δ ((T:ℝ)+δ)) _)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hpos := sub_pos.mpr (show s < b from hs.2)
  let t := (b-s).toNNReal
  have ht : (t:ℝ) = b-s := Real.coe_toNNReal _ hpos.le
  by_cases hu : t ≤ τ ω
  · have hj : b-s ∈ J := ⟨hpos,Real.toNNReal_le_iff_le_coe.mp hu⟩
    have heq : stoppedValue K e R δ T X (cut a T n) s ω =
        Unified.Laplace30.payoff (V K e R s) (X t ω) := by
      change Unified.Laplace30.payoff (V K e R (b-(min t (τ ω):ℝ≥0)))
        (X (min t (τ ω)) ω) = _
      rw [min_eq_left hu,ht,sub_sub_cancel]
    rw [show f (b-s) = costSlice a ω (b-s) from indicator_of_mem hj _]
    have hpay : ‖stoppedValue K e R δ T X (cut a T n) s ω‖ₑ ≤ 1 := by
      rw [heq,← ofReal_norm,Unified.Laplace30.payoff,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_one.mpr ((profile_test hk (hd.trans hs.1)).payoff_le _)
    unfold stoppedRate
    dsimp only
    rw [ite_eq_left hu,eNorm_mul]
    exact (mul_le_of_le_one_left' hpay).trans (spatial_cost ok r hk he hd hs.1.le R a ω (b-s))
  · unfold stoppedRate
    dsimp only
    rw [ite_eq_right hu,eNorm_zero]
    exact bot_le

omit [F.IsComplete P] in
theorem variation (ok : RootAux.Admissible α γ) (r : Regularization α)
    (h : Paths.PredictableField F.predictable a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (R : ℝ) (T : ℝ≥0) (X : Paths.Process Ω) (n : ℕ)
    (mg : AEStronglyMeasurable
      (Function.uncurry (stoppedRate r γ K e R δ T X a (cut a T n)))
      (((volume : Measure ℝ).restrict (Ioc δ ((T:ℝ)+δ))).prod P)) :
    ∀ᵐ ω ∂P,
      IntegrableOn (fun v => stoppedRate r γ K e R δ T X a (cut a T n) v ω)
        (Ioc δ ((T:ℝ)+δ)) ∧
      (∫ v in Ioc δ ((T:ℝ)+δ), |stoppedRate r γ K e R δ T X a (cut a T n) v ω|) ≤
        factor α K e δ * (n:ℝ) := by
  filter_upwards [mg.prodMk_right] with ω hm
  have hc := rate_bound ok r h hk he hd R T X n ω
  have hf := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=factor α K e δ)) (ENNReal.natCast_ne_top n)
  have hi : IntegrableOn (fun v => stoppedRate r γ K e R δ T X a (cut a T n) v ω)
      (Ioc δ ((T:ℝ)+δ)) :=
    ⟨hm,hasFiniteIntegral_iff_eNorm.mpr (hc.trans_lt (lt_top_iff_ne_top.mpr hf))⟩
  refine ⟨hi,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (factor_pos α hk he hd).le (Nat.cast_nonneg n))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _),
    ENNReal.ofReal_mul (factor_pos α hk he hd).le,ENNReal.ofReal_natCast]
  simpa only [Real.eNorm_eq_ofReal_abs] using hc

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
