import Unified.DotTakeover.B31.HistoryJump
import Unified.CoupleTrajectory
import Unified.RenewDual

/-! The time-space density class determines the actual path. On the
right of any fixed nonnegative time use averages of bounded continuous
pairings. The average can be formed on the L¹ coordinate alone. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight MeasurableSpace TopologicalSpace
namespace Decode


def step (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
theorem step_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def avg (g : ℝ → ℝ) (t : ℝ) (n : ℕ) :=
  (∫ s in Ioc t (t + step n), g s) / step n

theorem avg_limit {t x : ℝ} {g r : ℝ → ℝ} (hr : Tendsto r (𝓝[≥] t) (𝓝 x))
    (he : g =ᵐ[volume.restrict (Ioc t (t+1))] r)
    (hi : IntegrableOn g (Ioc t (t+1))) :
    Tendsto (avg g t) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh := half_pos hε
  obtain ⟨b,hb,hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (hr (Metric.ball_mem_nhds x hh))
  have ht : Tendsto (fun n => t + step n) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x:=t)).add step_zero
  filter_upwards [ht.eventually (gt_mem_nhds hb),
    ht.eventually (gt_mem_nhds (lt_add_one t))] with n hn hn'
  let J := Ioc t (t + step n)
  have hJ : J ⊆ Ioc t (t+1) := Ioc_subset_Ioc le_rfl hn'.le
  have hd := step_pos n
  have hvol : volume.real J = step n := by
    unfold J
    rw [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hd.le)]
    ring
  have hfin : volume J < ∞ := by simp [J,Real.volume_Ioc]
  have hnorm : ‖∫ s in J, g s - x‖ ≤ ε/2 * step n := by
    rw [← hvol]
    apply norm_setIntegral_le_of_norm_le_const_ae hfin
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioc),
      ae_restrict_of_ae_restrict_of_subset hJ he] with s hJ' he'
    rw [he',← dist_eq_norm]
    exact (Metric.mem_ball.mp (hs ⟨hJ'.1.le,hJ'.2.trans hn.le⟩)).le
  have hx : (∫ _s in J, x) = step n * x := by rw [setIntegral_const,hvol,smul_eq_mul]
  have heq : avg g t n - x = (∫ s in J, g s - x) / step n := by
    rw [integral_sub (hi.mono_set hJ) (integrableOn_const hfin.ne),hx]
    unfold avg
    change (∫ s in J, g s) / step n - x = _
    field_simp
  rw [dist_eq_norm,heq,norm_div,Real.norm_of_nonneg hd.le]
  exact lt_of_le_of_lt ((div_le_iff₀ hd).mpr hnorm) (half_lt_self hε)

def limitPair (t : ℝ≥0) (φ : ℝ →ᵇ ℝ) (e : Space) :=
  limsup (avg (pairing read φ e) t) atTop

theorem meas_limitPair (t : ℝ≥0) (φ : ℝ →ᵇ ℝ) : Measurable (limitPair t φ) := by
  refine Measurable.limsup (f:=fun n e => avg (pairing read φ e) t n) ?_
  intro n
  let T := (t:ℝ) + step n
  let J := Ioc (t:ℝ) T
  have hJ : MeasurableSet J := measurableSet_Ioc
  have hT : 0 ≤ T := add_nonneg t.coe_nonneg (step_pos n).le
  let w := J.indicator (fun _ => (1:ℝ))
  have hw : ∀ s ∈ Ioc 0 T, ‖w s‖ ≤ 1 := by
    intro s _
    by_cases h : s ∈ J <;> simp [w,h]
  have h := pair_cont coords.toL1Read hT φ
    (show Measurable w from measurable_const.indicator hJ) hw
  have hsub : J ⊆ Ioc 0 T := Ioc_subset_Ioc t.coe_nonneg le_rfl
  have he (e) : (∫ s in Ioc 0 T, w s * pairing read φ e s) =
      ∫ s in J, pairing read φ e s := by
    have he' : (fun s => w s * pairing read φ e s) = J.indicator (pairing read φ e) := by
      funext s
      by_cases h : s ∈ J <;> simp [w,h]
    rw [he',setIntegral_indicator hJ,inter_eq_self_of_subset_right hsub]
  simp_rw [he] at h
  exact h.measurable.div_const _

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a : ℝ} {ξ : Ω → FiniteMeasure ℝ} {v : Paths.Field Ω} {X : Paths.Process Ω}
    {Z : Ω → Space}

theorem pair_recovered (h : Shift.RandomPaths P F a ξ X v)
    (hz : represents P read Z v) (t : ℝ≥0) (φ : ℝ →ᵇ ℝ) :
    ∀ᵐ ω ∂P, limitPair t φ (Z ω) = Gaussian.pair (X t ω) φ := by
  let T := (t:ℝ)+1
  have hT : 0 ≤ T := by unfold T; positivity
  have hc := h.current_pair T.toNNReal
  rw [Real.coe_toNNReal T hT] at hc
  filter_upwards [h.cadlag,hz,hc] with ω hy hz' hc'
  have hs : Ioc (t:ℝ) T ⊆ Ioc 0 T := Ioc_subset_Ioc t.coe_nonneg le_rfl
  have he : pairing read φ (Z ω) =ᵐ[volume.restrict (Ioc (t:ℝ) T)]
      (fun s => Gaussian.pair (X s.toNNReal ω) φ) := by
    refine ae_restrict_of_ae_restrict_of_subset hs ?_
    filter_upwards [hc',ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hz'] with s h₁ h₂
    rw [h₁ φ]
    apply integral_congr_ae
    filter_upwards [h₂] with y hy'
    rw [hy',mul_comm]
  have hp : Continuous (fun μ : FiniteMeasure ℝ => Gaussian.pair μ φ) :=
    FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id φ
  have ht : Tendsto Real.toNNReal (𝓝[≥] (t:ℝ)) (𝓝[≥] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_real_toNNReal.continuousWithinAt
        (x:=(t:ℝ)) (s:=Ici (t:ℝ))).tendsto
    filter_upwards [self_mem_nhdsWithin] with s hs'
    exact show t ≤ s.toNNReal by simpa using Real.toNNReal_mono (mem_Ici.mp hs')
  have hr : Tendsto (fun s : ℝ => Gaussian.pair (X s.toNNReal ω) φ)
      (𝓝[≥] (t:ℝ)) (𝓝 (Gaussian.pair (X t ω) φ)) :=
    (hp.tendsto _).comp (((isRightContinuous_iff_continuousWithinAt_Ici.mp hy.isRightContinuous t).tendsto).comp ht)
  exact (avg_limit hr he ((pair_int coords.toL1Read hT φ (Z ω)).mono_set hs)).limsup_eq

def track (e : Space) : Couple.Track := fun i j =>
  let x := Real.exp (-limitPair (denseSeq ℝ≥0 i) (Resolve.probe j) e)
  ⟨min 1 x,le_min zero_le_one (Real.exp_pos _).le,min_le_left _ _⟩

theorem meas_track : Measurable track := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact (measurable_const.min
    (meas_limitPair (denseSeq ℝ≥0 i) (Resolve.probe j)).neg.exp).subtype_mk

def recorded (X : Paths.Process Ω) (ω : Ω) := Couple.encodePath (fun t => X t ω)

theorem track_recovered (h : Shift.RandomPaths P F a ξ X v)
    (hz : represents P read Z v) : track ∘ Z =ᵐ[P] recorded X := by
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    pair_recovered h hz (denseSeq ℝ≥0 i) (Resolve.probe j)] with ω hw
  funext i j
  apply Subtype.ext
  let μ := X (denseSeq ℝ≥0 i) ω
  change min 1 (Real.exp (-limitPair (denseSeq ℝ≥0 i) (Resolve.probe j) (Z ω))) =
    (Resolve.code μ j).val
  rw [hw i j]
  exact min_eq_right (Resolve.code μ j).property.2

end Decode
end SHEUnified.Group11.Fibre
