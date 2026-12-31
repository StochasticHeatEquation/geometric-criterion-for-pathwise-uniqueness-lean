import DotL11TiltPrice
import DotL11Untilt

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt

omit [F.IsRightContinuous] in
theorem price_bound (ok : RootAux.Admissible α γ) (r : Regularization α)
    (h : Paths.PredictableField F.predictable a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (R : ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    (∫⁻ s in Ioc δ ((T:ℝ)+δ), ‖price r γ K e R δ T a n s ω‖ₑ) ≤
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
    rw [show f (b-s) = costSlice a ω (b-s) from indicator_of_mem hj _]
    unfold price readPrice clock
    rw [ite_eq_left hu]
    exact spatial_cost ok r hk he hd hs.1.le R a ω (b-s)
  · unfold price readPrice clock
    rw [ite_eq_right hu,eNorm_zero]
    exact bot_le

private theorem section_meas (f : ℝ → Ω → ℝ)
    (h : Measurable (Function.uncurry f)) (ω : Ω) :
    Measurable (fun v => f v ω) := h.comp (measurable_prodMk_right (y:=ω))

theorem price_full (ok : RootAux.Admissible α γ) (r : Regularization α)
    (h : Paths.PredictableField F.predictable a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (R : ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    IntegrableOn (fun v => price r γ K e R δ T a n v ω) (Ioc δ ((T:ℝ)+δ)) ∧
      (∫ v in Ioc δ ((T:ℝ)+δ), |price r γ K e R δ T a n v ω|) ≤ factor α K e δ * (n:ℝ) := by
  have hc := price_bound ok r h hk he hd R T n ω
  have hf := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=factor α K e δ)) (ENNReal.natCast_ne_top n)
  have hm : Measurable (fun v => price r γ K e R δ T a n v ω) :=
    section_meas _ (price_actual h T n) ω
  have hi : IntegrableOn (fun v => price r γ K e R δ T a n v ω) (Ioc δ ((T:ℝ)+δ)) :=
    ⟨hm.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr (hc.trans_lt (lt_top_iff_ne_top.mpr hf))⟩
  refine ⟨hi,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (factor_pos α hk he hd).le (Nat.cast_nonneg n))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _),
    ENNReal.ofReal_mul (factor_pos α hk he hd).le,ENNReal.ofReal_natCast]
  simpa only [Real.eNorm_eq_ofReal_abs] using hc

theorem physical_rate (ok : RootAux.Admissible α γ) (r : Regularization α)
    (h : Paths.PredictableField F.predictable a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (R : ℝ) (T : ℝ≥0) (n : ℕ) :
    Rate F δ ((T:ℝ)+δ) (factor α K e δ * (n:ℝ)) (price r γ K e R δ T a n) :=
  ⟨mul_nonneg (factor_pos α hk he hd).le (Nat.cast_nonneg n),
   price_actual h T n,
   fun s _ => (price_past h T n s).1,
   fun s _ => (price_past h T n s).2,
   fun ω => (price_full ok r h hk he hd R T n ω).1,
   fun ω => (price_full ok r h hk he hd R T n ω).2⟩

def Matches (P : Measure Ω) (r : Regularization α) (γ K e R δ : ℝ)
    (T : ℝ≥0) (X : Paths.Process Ω) (a : Paths.Field Ω) (n : ℕ)
    (M : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ s ∈ Icc δ ((T:ℝ)+δ), ∀ᵐ ω ∂P,
    stoppedValue K e R δ T X (cut a T n) s ω =
      Real.exp (primitive ((T:ℝ)+δ) (price r γ K e R δ T a n) s ω) *
        M (clock ((T:ℝ)+δ) s) ω

theorem raw_tilt (ok : RootAux.Admissible α γ) (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (ht : ∀ n, ∃ M : ℝ≥0 → Ω → ℝ, Martingale M F P ∧ Matches P r γ K e R δ T X a n M) :
    RawStops r γ K e R δ T P μ X a := by
  refine ⟨cut a T,exhausted sol T,fun n => ?_⟩
  obtain ⟨M,hm,hz⟩ := ht n
  have hp := (scheme_data sol).predictable
  have hr := physical_rate ok r hp hk he hd R T n
  have mg := rate_meas sol K e R δ T n
  have hv := variation ok r hp hk he hd R T X n mg
  refine hr.remove hm hz (fun s ω => rate_price s ω n) ?_ ?_
  · refine (integrable_prod_iff' mg).mpr ⟨hv.mono (fun _ h => h.1),?_⟩
    refine (integrable_const (factor α K e δ * (n:ℝ))).mono'
      mg.prod_swap.norm.integral_prod_right' ?_
    filter_upwards [hv] with ω hw
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hw.2
  · filter_upwards [(scheme_data sol).initial] with ω hw
    simp [Unified.Laplace30.Coarse.stoppedValue,hw]

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
