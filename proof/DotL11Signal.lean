import DotL11Driver
import Unified.TailProjected
import Unified.BridgeDomain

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


namespace Tilt
open SHEClosed.Actual (amplitude amplitude_pred)

/-- The original scheme amplitude, including the spatial gate and the smoothing
parameter. Both branches use this very same stopped function. -/
def signal (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0) (a : Paths.Field Ω) (n : ℕ) :=
  stopField (fun ω => (cut a T n ω : WithTop ℝ≥0))
    (fun t ω y => (amplitude r.scheme γ a t ω y : ℝ) * V K e R ((T:ℝ)+δ-t) y)

theorem signal_pred (hp : Paths.PredictableField F.predictable a)
    (r : Regularization α) (γ K e R δ : ℝ) (T : ℝ≥0) (n : ℕ) :
    PredictableField F (signal r γ K e R δ T a n) := by
  apply PredictableField.stopField _ (cut_stop hp T n)
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ha : Measurable (fun p : (ℝ≥0 × Ω) × ℝ =>
      amplitude r.scheme γ a p.1.1 p.1.2 p.2) := amplitude_pred r.scheme γ hp
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F:=F)).comp measurable_fst
  have hv : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => V K e R ((T:ℝ)+δ-p.1.1) p.2) := by
    unfold V square
    fun_prop
  exact (measurable_coe_nnreal_real.comp ha).mul hv

omit m in
theorem amplitude_eq_active (r : Regularization α) (hg : 0 < γ)
    (a : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    (amplitude r.scheme γ a t ω y : ℝ) = active r.D r.ξ γ y (a t ω y) := by
  by_cases hy : y ∈ r.D
  · have hx : 0 ≤ ((a t ω y:ℝ)+r.ξ)^γ-r.ξ^γ :=
      sub_nonneg.mpr (Real.rpow_le_rpow r.positive.le
        (le_add_of_nonneg_left (NNReal.coe_nonneg _)) hg.le)
    simp [SHEClosed.Actual.amplitude,Regularization.scheme,active,hy,
      Real.coe_toNNReal _ hx]
  simp [SHEClosed.Actual.amplitude,Regularization.scheme,active,hy]

omit m in
theorem signal_nonneg (hk : 0 < K) (hd : 0 < δ)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) (n : ℕ) : 0 ≤ signal r γ K e R δ T a n t ω y := by
  unfold signal stopField
  split
  · rename_i ht
    have ht' := (WithTop.coe_le_coe.mp ht.2).trans (cut_le a T n ω)
    have hs : 0 < (T:ℝ)+δ-t := by linarith [NNReal.coe_le_coe.mpr ht']
    exact mul_nonneg (NNReal.coe_nonneg _) (V_pos hk hs).le
  exact le_rfl

def signalCost (α K e δ : ℝ) (n : ℕ) := ENNReal.ofReal ((K*δ^(-e))^α) * n

theorem signalCost_ne (α K e δ : ℝ) (n : ℕ) : signalCost α K e δ n ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)

omit m in
theorem signal_point (ok : RootAux.Admissible α γ) (r : Regularization α)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ) (R : ℝ) (T : ℝ≥0) (n : ℕ)
    (a : Paths.Field Ω) (s : ℝ) (ω : Ω) (y : ℝ) :
    ‖signal r γ K e R δ T a n s.toNNReal ω y‖ₑ ^ α ≤
      ENNReal.ofReal ((K*δ^(-e))^α) * (costField a s.toNNReal ω y : ℝ≥0∞) := by
  have ha := zero_lt_one.trans ok.lower
  rw [Real.eNorm_of_nonneg (signal_nonneg hk hd _ _ _ _),
      ENNReal.ofReal_rpow_of_nonneg (signal_nonneg hk hd _ _ _ _) ha.le]
  unfold signal stopField
  split
  · rename_i ht
    let t := s.toNNReal
    have ht' := (WithTop.coe_le_coe.mp ht.2).trans (cut_le a T n ω)
    have hs : δ ≤ (T:ℝ)+δ-t := by
      have hu : (t:ℝ) ≤ T := NNReal.coe_le_coe.mpr ht'
      linarith only [hu]
    have hp := hd.trans_le hs
    have hv : K*((T:ℝ)+δ-t)^(-e) ≤ K*δ^(-e) := by
      rw [Real.rpow_neg hp.le,Real.rpow_neg hd.le]
      apply mul_le_mul_of_nonneg_left _ hk.le
      simpa only [one_div] using one_div_le_one_div_of_le
        (show 0 < δ^e by positivity) (Real.rpow_le_rpow hd.le hs he.le)
    have hV := Real.rpow_le_rpow (V_pos (e:=e) (R:=R) (y:=y) hk hp).le
      (((profile_test hk hp).bound y).trans hv) ha.le
    have hA := active_power_majorant ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩ r y
      (NNReal.coe_nonneg (a t ω y))
    rw [Real.mul_rpow (NNReal.coe_nonneg _) (V_pos hk hp).le,
        amplitude_eq_active r ok.pos,mul_comm]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul hV hA
      (Real.rpow_nonneg (active_nn r.D r.positive ok.pos _ _) _) (by positivity))).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    simp only [costField,t,← NNReal.coe_pow,← NNReal.coe_add,ENNReal.ofReal_coe_nnreal,le_refl]
  rw [Real.zero_rpow ha.ne',ENNReal.ofReal_zero]
  exact bot_le

omit [F.IsRightContinuous] in
theorem signal_clock (ok : RootAux.Admissible α γ) (r : Regularization α)
    (hp : Paths.PredictableField F.predictable a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (R : ℝ) (T : ℝ≥0) (n : ℕ) (u : ℝ≥0) (ω : Ω) :
    Tail.clock α 0 u (signal r γ K e R δ T a n) ω ≤ signalCost α K e δ n := by
  let f := (Ioc (0:ℝ) (cut a T n ω : ℝ)).indicator (costSlice a ω)
  have hf : (∫⁻ s : ℝ, f s) ≤ n := by
    unfold f
    rw [lintegral_indicator measurableSet_Ioc]
    exact cut_bound hp T n ω
  unfold signalCost
  refine le_trans ?_ (mul_le_mul_right hf _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold Tail.clock
  rw [NNReal.coe_zero]
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioc (0:ℝ) (u:ℝ)) _)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  by_cases h : s ≤ (cut a T n ω : ℝ)
  · rw [show f s = costSlice a ω s from indicator_of_mem (And.intro hs.1 h) _,
       costSlice,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun y => signal_point ok r hk he hd R T n a s ω y
  have h' : ¬ ((s.toNNReal : WithTop ℝ≥0) ≤ (cut a T n ω : WithTop ℝ≥0)) :=
    fun h₀ => h (Real.toNNReal_le_iff_le_coe.mp (WithTop.coe_le_coe.mp h₀))
  simp only [signal,stopField,h',and_false,ite_false,eNorm_zero,
    ENNReal.zero_rpow_of_pos (zero_lt_one.trans ok.lower),lintegral_zero,zero_le]

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
