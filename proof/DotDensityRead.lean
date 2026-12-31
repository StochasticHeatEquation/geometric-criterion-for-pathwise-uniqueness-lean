import DotSlab
import Actual.Recovery

/-! Reading the nonnegative density from the signed observation space.
The chosen representative need not be jointly measurable as a function
of the class and the point. All estimates are made on individual slabs. -/
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.PathSpace.DotFinite
open SHEClosed.Actual.PathSpace.Group08 Group17.StableArray
open SHEClosed.Actual.Limit DotIntegrals.Recorded G23.Fields G23.Coefficient
open scoped NNReal ENNReal G23.Coefficient.Parameters
noncomputable section
namespace DotIntegrals.Regularization
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
variable {m T : ℕ} {r : Parameters}
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F₀ : Filtration ℝ≥0 mΩ}
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)}
open Unified.Mild
open SHEClosed.Conditional (pairing averaged_identity RampLaws)
open SHEClosed.Actual (realRead L1Read LocalField Averaged Tests second flat flat_good
  realized_tests realized_white stable_limit_ramps gaussian_recovery stable_recovery
  rampAt ramp_agrees ramp_good horizon_ibp residual_int residual_cont)
open scoped BoundedContinuousFunction CompactlySupported

def view (i : Fin m) (x : Observed slabs m) (s : ℝ≥0) (y : ℝ) : ℝ≥0 :=
  ((x.1 i).property.choose (s,y)).toNNReal

theorem view_meas (i : Fin m) (x : Observed slabs m) :
    Measurable (realRead (view i) x) :=
  NNReal.continuous_coe.measurable.comp
    (measurable_real_toNNReal.comp ((x.1 i).property.choose_spec.1.comp
      ((NNReal.continuous_coe.measurable.comp
        (measurable_real_toNNReal.comp measurable_fst)).prodMk measurable_snd)))

def firstLp (i : Fin m) (T : ℕ) (x : Observed slabs m) := ((x.1 i).val T).1

theorem first_cont (i : Fin m) (T : ℕ) : Continuous (firstLp i T) := by
  have hx : Continuous (fun x : Observed slabs m => x.1 i) :=
    (continuous_apply i).comp continuous_fst
  exact ((continuous_apply T).comp (continuous_subtypeVal.comp hx)).fst

theorem view_eq (i : Fin m) (T : ℕ) (x : Observed slabs m) :
    ∀ᵐ z ∂slabs T, realRead (view i) x z = max (firstLp i T x z) 0 := by
  filter_upwards [(ae_restrict_mem (measurable_fst measurableSet_Ioo) :
    ∀ᵐ z ∂slabs T, z.1 ∈ Ioo 0 ((T:ℝ)+1)),((x.1 i).property.choose_spec.2 T).1] with z hz he
  simp only [realRead,view,Real.coe_toNNReal _ hz.1.le,firstLp,he,Real.coe_toNNReal']

theorem view_mem (i : Fin m) (T : ℕ) (x : Observed slabs m) :
    MemLp (realRead (view i) x) 1 (slabs T) := by
  refine (Lp.memLp (firstLp i T x)).of_le (view_meas i x).aestronglyMeasurable ?_
  filter_upwards [view_eq i T x] with z hz
  rw [hz]
  rcases le_total (firstLp i T x z) 0 with h|h
  · simp [max_eq_right h]
  · rw [max_eq_left h]

theorem max_gap (a b : ℝ) : ‖max a 0 - max b 0‖ ≤ ‖a-b‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
  have h := le_abs_self (a-b)
  have h' := neg_le_abs (a-b)
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem view_tends (i : Fin m) (T : ℕ) (x : Observed slabs m)
    {ν : Measure Plane} (hν : ν ≤ slabs T) :
    Tendsto (fun y => eLpNorm (realRead (view i) y - realRead (view i) x) 1 ν)
      (𝓝 x) (𝓝 0) := by
  have ht : Tendsto (fun y => ‖firstLp i T y - firstLp i T x‖ₑ) (𝓝 x) (𝓝 0) := by
    simpa using (((first_cont i T).tendsto x).sub (tendsto_const_nhds (x:=firstLp i T x))).eNorm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun y => ?_)
  rw [Lp.eNorm_def,eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
  refine (eLpNorm_mono_measure _ hν).trans
    (eLpNorm_mono_ae ((view_meas i y).sub (view_meas i x)).aestronglyMeasurable ?_)
  filter_upwards [view_eq i T x,view_eq i T y] with z hx hy
  simp only [Pi.sub_apply,hx,hy]
  exact max_gap _ _

theorem view_read (i : Fin m) : L1Read (view i) := by
  have hsub (t : ℝ) (T : ℕ) (ht : t ≤ T) : (volume.restrict (Ioc 0 t)).prod (volume : Measure ℝ) ≤ slabs T := by
    rw [slab_clock]
    apply SHEClosed.Actual.PathSpace.sub_strip
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  constructor
  · intro x t _
    obtain ⟨N,hN⟩ := exists_nat_ge t
    exact (memLp_one_iff_integrable.mp (view_mem i N x)).mono_measure (hsub t N hN)
  · intro x t _
    obtain ⟨N,hN⟩ := exists_nat_ge t
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (view_tends i N x (hsub t N hN))
    simp only [Function.comp_def,ENNReal.toReal_zero] at ht
    refine ht.congr' (.of_forall fun y => ?_)
    have hm := ((view_mem i N y).sub (view_mem i N x)).mono_measure (hsub t N hN)
    rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hm.aestronglyMeasurable]
    rfl

theorem Realized.rep {X : Ω → Observed slabs m} {v : Fin m → Paths.Field Ω}
    (h : Realized P F₀ X v) (i : Fin m) : represents P (view i) X (v i) := by
  filter_upwards [ae_all_iff.mpr (h.density i)] with ω hw
  have he (T : ℕ) : realRead (view i) (X ω) =ᵐ[Clock.spaceTime (↑(T+1 : ℕ))]
      ClockRoot.realField (v i) ω := by
    rw [← slab_clock]
    filter_upwards [view_eq i T (X ω),hw T] with z hz he
    rw [hz,firstLp,he]
    exact max_eq_left (show 0 ≤ ClockRoot.realField (v i) ω z from NNReal.coe_nonneg _)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [ae_all_iff.mpr (fun T : ℕ =>
    (ae_restrict_iff' measurableSet_Ioc).mp (Measure.ae_ae_of_ae_prod (he T)))] with t ht ht'
  obtain ⟨N,hN⟩ := exists_nat_ge t
  have hle : t ≤ (↑(↑(N+1 : ℕ) : ℝ≥0) : ℝ) := by
    exact hN.trans (by norm_cast; omega)
  filter_upwards [ht N ⟨ht',hle⟩] with y hy
  exact NNReal.eq hy

end DotIntegrals.Regularization
end
