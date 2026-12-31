import Actual.Weak
import Actual.Scheme
import Unified.ConvMild
import Unified.GaussianClock
import Unified.StableEquation

/- Local specialization of Group05Review and MildPair05 to Actual.OrderedData.
   Use the original paths and amplitude, with no nonzero or fixed-time clause.
   M is built on the original W or D. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Unified.Conv
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open Unified.Paths (WeakData)

/- These two predicates only unpack the data and differential equation
   in the repository's WhitePath and MarkedPath. Exponent restrictions
   enter the estimates separately. -/
namespace Unified.Local16.ClockRoot
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {δ : Stable.Index}

abbrev WhiteEquation (W : SheTheorem.WhiteNoise P F) (b : Scheme 2) (γ : ℝ)
    (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (v : Paths.Field Ω) : Prop :=
  ∃ hd : Paths.WeakData P F 2 μ X v, ∀ f, ∀ hf : Gaussian.IsTest f,
    Gaussian.WeakIdentity W 1 μ X (amplitude b γ v) (amplitude_pred b γ hd.predictable) f hf

abbrev MarkedEquation (D : Stable.MarkedPRM δ P F) (b : Scheme δ.val) (γ : ℝ)
    (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (v : Paths.Field Ω) : Prop :=
  ∃ _ : Paths.WeakData P F δ.val μ X v, ∀ f, Gaussian.IsTest f →
    Stable.LocalIdentity D 1 μ X (amplitude b γ v) f
end Unified.Local16.ClockRoot

open Unified.Local16.ClockRoot (WhiteEquation MarkedEquation)

namespace Unified.Gaussian.RootPath
open Unified.Clock SheTheorem
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {β C : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {v : Paths.Field Ω}
    {b : Scheme 2}

theorem local_budget (h : WhiteEquation W b β μ X v) (hC : 0 ≤ C)
    (L R : ℕ) (T : ℝ≥0) (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C) :
    ∃ A : Ω → ℝ≥0∞, AEMeasurable A P ∧
      (∫⁻ ω, A ω ∂P) ≤ ENNReal.ofReal (cap C T L ^ 2) ∧
      ∀ᵐ ω ∂P, Below (fun s => X s ω) T L →
        (∫⁻ p in {p : ℝ × ℝ | |p.2| ≤ (R : ℝ)}, power (amplitude b β v) (2*(1 : ℝ)) ω p ∂spaceTime T) ≤ A ω := by
  have ht : IsTest (test R) := test_smooth R
  obtain ⟨_,hL,he⟩ := h.choose_spec _ ht
  let H := integrand (1 : ℝ) (amplitude b β v) (fun p => test R p.2)
  have hH : PredictableField F H := predictable_integrand (amplitude_pred b β h.choose.predictable) (1 : ℝ)
    (ht.1.continuous.measurable.comp measurable_snd)
  obtain ⟨A,hm,hb,ha⟩ := walsh_clock W hH hL (cap_pos hC T L) T
  refine ⟨A,hm,hb,?_⟩
  filter_upwards [ha,he,h.choose.initial] with ω haw hew hinit
  intro low
  have hposOne : (0:ℝ) ≤ 1 := zero_le_one
  refine (energy_core hposOne (amplitude b β v) (amplitude_pred b β h.choose.predictable) ω T R).trans (haw ?_)
  intro t ht'
  apply noise_lt_cap (ω := ω) hC hd ht' low
  rw [hinit]
  exact (hew t).2.2.2

theorem clock (h : WhiteEquation W b β μ X v) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (∫⁻ p, power (amplitude b β v) (2*(1 : ℝ)) ω p ∂spaceTime T) < ∞ := by
  obtain ⟨C,hC,hd⟩ := test_second_bound
  have hb (R : ℕ) (y : ℝ) : ‖deriv (deriv (test R)) y‖ ≤ C := by
    refine (hd R y).trans (div_le_self hC ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  choose A hm he hc using fun L R => local_budget h hC L R T (hb R)
  refine finite_of_local_bounds T (amplitude b β v) (2*(1 : ℝ)) h.choose.cadlag
    (ae_of_all _ fun ω => (measurable_power (amplitude_pred b β h.choose.predictable) _ ω).aemeasurable)
    A hm (fun L => ⟨_, ENNReal.ofReal_lt_top, Eventually.of_forall (he L)⟩) ?_
  filter_upwards [ae_all_iff.mpr (fun L => ae_all_iff.mpr (hc L))] with ω hw
  exact fun L low => Eventually.of_forall (fun R => hw L R low)

theorem global_clock (h : WhiteEquation W b β μ X v) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power (amplitude b β v) (2*(1 : ℝ)) ω p ∂spaceTime T) < ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => clock h n)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  refine lt_of_le_of_lt (lintegral_mono' ?_ le_rfl) (hw n)
  exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr hn.le)) le_rfl) le_rfl

end Unified.Gaussian.RootPath

namespace Unified.Stable.RootPath
open Unified.Clock Unified.Gaussian
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {v : Paths.Field Ω} {β : ℝ}
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {D : MarkedPRM a P F}
    [F.IsComplete P] [F.IsRightContinuous] {b : Scheme a.val}

omit [F.IsRightContinuous] in
theorem no_large (h : MarkedEquation D b β μ X v) (T : ℝ≥0) (L R : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C) :
    ∀ᵐ ω ∂P, Below (fun s => X s ω) T L →
      D.N ω (jumps T R (2 * band C T L) (1 : ℝ) (amplitude b β v) ω) = 0 := by
  obtain ⟨_,I,hi',he⟩ := h.choose_spec _ (test_smooth R)
  have hi := hi'.isIntegral
  obtain ⟨j,hj,hj'⟩ := ucp_subsequence_one
    (f := fun n t ω => primitive a (D.N ω) (markField (1 : ℝ) (amplitude b β v) (test R) ω) n t)
    (g := I) (T := T) (hi T 1 one_pos)
  filter_upwards [hj',he,h.choose.initial,D.finite_on_exhaustion,D.unit_atoms,D.positive_marks]
    with ω hw hew hinit hn ha hz
  intro low
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ha,hz] with p hp hpos
  rintro ⟨ht,hlarge⟩
  apply hlarge.not_ge
  rw [← max_eq_left hpos.le]
  apply jump_bound (a := a) (N := D.N ω) (H := markField (1 : ℝ) (amplitude b β v) (test R) ω)
    (fun n => (hn n).ne) hp (markField_measurable (amplitude_pred b β h.choose.predictable) (1 : ℝ)
      (test_smooth R).1.continuous.measurable ω) _ ht.1 ht.2
  · intro hf
    obtain ⟨k,hk,hk'⟩ := (hw.and (hj.tendsto_atTop.eventually hf)).exists
    apply hk'
    intro t ht'
    have h2 : 0 < Real.sqrt 2 := by positivity
    have hv := noise_lt_cap (v := I t ω / Real.sqrt 2) (ω := ω) hC hd ht' low (by
      rw [hinit,mul_div_cancel₀ _ h2.ne']
      exact (hew t).2.2.2)
    rw [abs_div,abs_of_pos h2,div_lt_iff₀ h2] at hv
    unfold band
    have ht1 := abs_le.mp (hk t ht')
    have ht2 := abs_lt.mp hv
    apply abs_le.mpr
    constructor <;> linarith
  · intro q
    exact mul_nonneg (mul_nonneg (test_nonneg _ _) (Real.rpow_nonneg (by positivity) _))
      (le_max_right _ _)

omit [F.IsRightContinuous] in
theorem clock (h : MarkedEquation D b β μ X v) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (∫⁻ p, power (amplitude b β v) (a.val*(1 : ℝ)) ω p ∂spaceTime T) < ∞ := by
  obtain ⟨C,hC,hd⟩ := test_second_bound
  have hb (R : ℕ) (y : ℝ) : ‖deriv (deriv (test R)) y‖ ≤ C := by
    refine (hd R y).trans (div_le_self hC ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have ha := zero_lt_one.trans a.property.1
  have hj : 0 ≤ a.val*(1 : ℝ) := mul_nonneg ha.le zero_le_one
  have hp (L : ℕ) : 0 < 2 * band C T L := by
    have := cap_pos hC T L
    unfold band
    positivity
  filter_upwards [h.choose.cadlag,
    ae_all_iff.mpr (fun L => D.clock_of_void (amplitude_pred b β h.choose.predictable) hj T (hp L)),
    ae_all_iff.mpr (fun L => ae_all_iff.mpr (fun R => no_large h T L R hC (hb R)))]
    with ω hx hv hn
  obtain ⟨L,hl⟩ := below_some_level hx T
  exact hv L (fullJump_null _ _ _ _ _ _ (fun R => hn L R hl))

omit [F.IsRightContinuous] in
theorem global_clock (h : MarkedEquation D b β μ X v) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power (amplitude b β v) (a.val*(1 : ℝ)) ω p ∂spaceTime T) < ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => clock h n)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  refine lt_of_le_of_lt (lintegral_mono' ?_ le_rfl) (hw n)
  exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr hn.le)) le_rfl) le_rfl

end Unified.Stable.RootPath

namespace Unified.Clock.RootPath
open Unified.Paths
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Process Ω} {u : Paths.Field Ω}

theorem clock_one_bound {α : ℝ} {μ : FiniteMeasure ℝ} (h : WeakData P F α μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ L : ℕ, Below (fun t => X t ω) T L →
      (∫⁻ p, power u 1 ω p ∂spaceTime T) ≤ (L : ℝ≥0∞) * T := by
  filter_upwards [h.cadlag, Measure.ae_ae_of_ae_prod h.leftDensity] with ω hx hu
  intro T L hb
  unfold spaceTime
  rw [lintegral_prod _ (measurable_power h.predictable 1 ω).aemeasurable]
  have he : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      (∫⁻ y, power u 1 ω (s, y)) ≤ L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset (show Ioc (0:ℝ) (T:ℝ) ⊆ Ioi 0 from Ioc_subset_Ioi_self) hu]
      with s hs hs'
    have hmass := hb.left_mass hx (Real.toNNReal_pos.mpr hs.1)
      (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    change ((Function.leftLim (fun t => X t ω) s.toNNReal : FiniteMeasure ℝ) : Measure ℝ) =
      densityMeasure (u s.toNNReal ω) at hs'
    rw [hs', densityMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hmass
    simpa only [power, ENNReal.rpow_one] using hmass
  apply (lintegral_mono_ae he).trans_eq
  simp [Real.volume_Ioc]

/-- Global clock when j = α γ = 1. One exceptional set works for all horizons.
No absolute continuity hypothesis on the deterministic start is required. -/
theorem clock_one {α : ℝ} {μ : FiniteMeasure ℝ} (h : WeakData P F α μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u 1 ω p ∂spaceTime T) < ∞ := by
  filter_upwards [h.cadlag, clock_one_bound h] with ω hx hb
  intro T
  obtain ⟨L, hL⟩ := below_some_level hx T
  exact (hb T L hL).trans_lt (ENNReal.mul_lt_top (by simp) (by simp))

end Unified.Clock.RootPath

namespace Unified.Conv.RootPath
variable {Ω : Type*} {T : ℝ≥0} {u : Paths.Field Ω} {ω : Ω}

theorem field_integrable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {α : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    (h : WeakData P F α μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Integrable (field T u ω) volume := by
  filter_upwards [Clock.RootPath.clock_one h] with ω hw
  intro T
  rw [field, integrable_indicator_iff (measurableSet_Ioc.preimage measurable_fst),
    IntegrableOn, ← spaceTime_eq]
  constructor
  · have hm := (Clock.measurable_power h.predictable 1 ω).ennreal_toReal
    simpa [Clock.power] using hm.aestronglyMeasurable (μ := Clock.spaceTime T)
  · rw [hasFiniteIntegral_iff_eNorm]
    simpa [Clock.power] using hw T

end Unified.Conv.RootPath

namespace Unified.Conv.RootPath
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {a : ℝ} {T : ℝ≥0} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {M : ℝ≥0 → Ω → Space}

theorem represents (h : WeakData P F a μ X u)
    (he : ∀ G : Mild.Source, ∀ᵐ ω ∂P, (∫ s in Ioc (0:ℝ) T, G.observe u ω s) =
      inner ℝ (test G) (init T μ + M T ω)) :
    ∀ᵐ ω ∂P, Represents T μ u M ω := by
  have hid : ∀ᵐ ω ∂P, field T u ω =ᵐ[volume] (init T μ + M T ω : Space) := by
    refine separate (f := field T u) (k := fun ω => ⇑(init T μ + M T ω : Space))
      ((field_integrable h).mono fun _ hw => (hw T).locallyIntegrable)
      (.of_forall fun _ => (Lp.memLp _).locallyIntegrable (by norm_num)) fun G => ?_
    filter_upwards [field_integrable h, he G] with ω hi hj
    rw [integral_field (hi T), hj, test_pair]
  filter_upwards [hid] with ω hw
  refine ⟨(Lp.memLp _).ae_eq hw.symm, hw, (field_ae hw).trans ?_⟩
  have add : (init T μ + M T ω : Space) =ᵐ[Clock.spaceTime T]
      (⇑(init T μ) + ⇑(M T ω)) := by
    rw [spaceTime_eq]
    exact ae_restrict_of_ae (Lp.coeFn_add _ _)
  filter_upwards [add, init_ae T μ] with p hp hi
  rw [hp, Pi.add_apply, hi]

end Unified.Conv.RootPath
namespace Unified.Conv.RootPath
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {γ : ℝ}
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {W : SheTheorem.WhiteNoise P F}
    {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {c : Scheme 2} {d : Scheme α.val}
    {ι : Type*} [Countable ι]

theorem gaussian_clock (h : WhiteEquation W c γ μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock 2 0 T (integrand T 1 (amplitude c γ u)) ω ≠ ∞ := by
  filter_upwards [Gaussian.RootPath.global_clock h] with ω hw
  exact integrand_clock (amplitude_pred c γ h.choose.predictable) (by norm_num) (hw T).ne

omit [F.IsRightContinuous] in
theorem stable_clock (h : MarkedEquation D d γ μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock α.val 0 T (integrand T 1 (amplitude d γ u)) ω ≠ ∞ := by
  filter_upwards [Stable.RootPath.global_clock h] with ω hw
  exact integrand_clock (amplitude_pred d γ h.choose.predictable) (zero_lt_one.trans α.property.1) (hw T).ne

theorem gaussian_exists (h : WhiteEquation W c γ μ X u) (b : HilbertBasis ι ℝ Space) (T : ℝ≥0) :
    ∃ M, Tail.Walsh W b (integrand_pred (amplitude_pred c γ h.choose.predictable) T 1) (gaussian_clock h T) M :=
  Tail.walsh_exists b W _ _

theorem stable_exists (h : MarkedEquation D d γ μ X u) (b : HilbertBasis ι ℝ Space) (T : ℝ≥0) :
    ∃ M, Tail.Jump b D (integrand T 1 (amplitude d γ u)) 0 T univ M :=
  Tail.jump_exists b D (integrand_pred (amplitude_pred d γ h.choose.predictable) T 1) MeasurableSet.univ (stable_clock h T)

end Unified.Conv.RootPath

namespace Unified.Mild
open Unified.Paths
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Process Ω} {u : Paths.Field Ω} {α : ℝ} {μ : FiniteMeasure ℝ}

theorem weak_density_root (h : WeakData P F α μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T),
      (X s.toNNReal ω : Measure ℝ) = densityMeasure (u s.toNNReal ω) := by
  filter_upwards [h.cadlag, Measure.ae_ae_of_ae_prod h.leftDensity] with ω hy hu
  filter_upwards [ae_restrict_of_ae (current_eq_left hy),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hu] with s he hs
  exact (congrArg FiniteMeasure.toMeasure he).trans hs

theorem weak_pair_root (h : WeakData P F α μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), ∀ f : ℝ → ℝ,
      Gaussian.pair (X s.toNNReal ω) f = ∫ x, f x * (u s.toNNReal ω x : ℝ) := by
  filter_upwards [weak_density_root h T] with ω hω
  filter_upwards [hω] with s hs
  intro f
  have hu : Measurable (u s.toNNReal ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := h.predictable
    exact hm.comp ((measurable_const (a := (s.toNNReal,ω))).prodMk measurable_id)
  unfold Gaussian.pair
  rw [hs,densityMeasure,integral_withDensity_eq_integral_smul hu]
  simp only [NNReal.smul_def,smul_eq_mul,mul_comm]

open Unified.Gaussian
variable {T : ℝ≥0} {J : Test → Ω → ℝ}
theorem Operator.weak_duality_root
    (op : Operator P X T J) (h : WeakData P F α μ X u) (G : Source) :
    Good (G.potential T) ∧ ∀ᵐ ω ∂P, IntegrableOn (G.observe u ω) (Ioc (0:ℝ) T) ∧
      (∫ s in Ioc (0:ℝ) T, G.observe u ω s) = pair μ (G.start T) + J (G.potential T) ω := by
  obtain ⟨hg,he⟩ := op.spacetime h.cadlag h.initial G
  refine ⟨hg,?_⟩
  filter_upwards [he,weak_pair_root h T] with ω hw hp
  have hh : G.observe u ω =ᵐ[volume.restrict (Ioc (0:ℝ) T)]
      fun s => pair (X s.toNNReal ω) (G.slice s) := hp.mono fun s hs => (hs (G.slice s)).symm
  exact ⟨hw.1.congr_fun_ae hh.symm, (integral_congr_ae hh).trans hw.2⟩
end Unified.Mild

section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    (W : WhiteNoise P F) {H : ℝ≥0 → Ω → ℝ → ℝ}
    {τ : Ω → WithTop ℝ≥0}

open Unified.Clock Unified.Mild
structure RootInput (W : WhiteNoise P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  nonneg : 0 ≤ γ
  predictable : Paths.PredictableField F.predictable u
  clock : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, (∫⁻ p, power u (2*γ) ω p ∂spaceTime T) < ∞
  equation : ∀ f, ∀ hf : IsTest f, WeakIdentity W γ μ X u predictable f hf

theorem root_input {β : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {v : Paths.Field Ω} {c : Scheme 2} (h : WhiteEquation W c β μ X v) :
    RootInput W 1 μ X (amplitude c β v) :=
  ⟨zero_le_one,amplitude_pred c β h.choose.predictable,
    fun T => RootPath.clock h T,h.choose_spec⟩

variable {W} {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {f g : Test} (h : RootInput W γ μ X u)
namespace RootInput

include h in
theorem testLocal (hf : Good f) : LocallySquareIntegrable P (integrand γ u f) := by
  obtain ⟨B,hB⟩ := hf.2
  have hγ : 0 ≤ γ := h.nonneg
  intro t
  filter_upwards [h.clock t] with ω hw
  have hfin := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := B^2)) hw
  rw [spaceTime, lintegral_prod _ (measurable_power h.predictable _ ω).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hfin
  refine (lt_of_le_of_lt (lintegral_mono ?_) hfin).ne
  intro s
  dsimp only [spatialEnergy]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  simp only [integrand,power,Real.eNorm_eq_ofReal_abs,abs_pow,abs_mul,mul_pow,
    abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
    ENNReal.ofReal_mul (sq_nonneg _)]
  apply mul_le_mul' (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hB (s.toNNReal,y)) 2))
  rw [← Real.rpow_two, ← Real.rpow_mul (NNReal.coe_nonneg _),mul_comm γ,
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) (by positivity),ENNReal.ofReal_coe_nnreal]

open Unified.Gaussian.Solution (baseStop goodOne stopProduct)
include h in
theorem stopTime (k : ℕ) : IsStoppingTime F (baseStop γ u k) :=
  (predictable_integrand h.predictable γ goodOne.1).isStoppingTime_energyStop k

include h in
theorem stopCover : ∀ᵐ ω ∂P, Tendsto (fun k => baseStop γ u k ω) atTop (𝓝 ⊤) :=
  ((h.testLocal goodOne).isLocalizingSequence
    (predictable_integrand h.predictable γ goodOne.1)).tendsto_top

include h in
theorem stopMem (hf : Good f) (k : ℕ) :
    MemLp (zeroExtendField (stopField (baseStop γ u k) (integrand γ u f)))
      2 (volume.prod (P.prod volume)) := by
  obtain ⟨B,hB⟩ := hf.2
  have h1 := (predictable_integrand h.predictable γ goodOne.1).memLp_energyStop (P:=P) k
  apply (h1.norm.const_mul B).mono'
    (((predictable_integrand h.predictable γ hf.1).stopField
      (h.stopTime k)).measurable_zeroExtend.aestronglyMeasurable)
  filter_upwards with p
  change ‖zeroExtendField (stopField (baseStop γ u k) (integrand γ u f)) p‖ ≤
    B * ‖zeroExtendField (stopField (baseStop γ u k) (integrand γ u 1)) p‖
  simp only [zeroExtendField,stopField,integrand,Pi.one_apply,one_mul]
  split_ifs <;> simp only [norm_zero,mul_zero,le_refl,norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

def part (hf : Good f) (k : ℕ) (T : ℝ≥0) : Lp ℝ 2 P :=
  integralUpTo W ((predictable_integrand h.predictable γ hf.1).stopField
    (h.stopTime k)) (h.stopMem hf k) T

theorem part_agrees (hf : Good f) (k : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ baseStop γ u k ω →
      localIntegral W (predictable_integrand h.predictable γ hf.1) (h.testLocal hf) T ω =
        h.part hf k T ω :=
  localIntegral_agrees_stop W _ _ (h.stopTime k) (h.stopMem hf k) T

theorem part_add (hf : Good f) (hg : Good g) (hs : Good (f + g)) (k : ℕ) (T : ℝ≥0) :
    h.part hs k T = h.part hf k T + h.part hg k T := by
  unfold part integralUpTo predictableIntegral
  rw [← map_add]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  change (timeWindow_memLp (h.stopMem hs k) 0 T).toLp _ =
    (timeWindow_memLp (h.stopMem hf k) 0 T).toLp _ + (timeWindow_memLp (h.stopMem hg k) 0 T).toLp _
  rw [← MemLp.toLp_add]
  apply MemLp.toLp_congr
  filter_upwards with p
  simp only [Pi.add_apply, stopProduct γ u (f + g), stopProduct γ u f, stopProduct γ u g, add_mul]

theorem part_block {φ : ℝ → ℝ} {s t T : ℝ≥0} (hs : s ≤ t) (ht : t ≤ T)
    (hb : Good (block s t φ)) (hp : Good (fun z => φ z.2)) (k : ℕ) :
    h.part hb k T = h.part hp k t - h.part hp k s := by
  unfold part
  rw [integralUpTo_sub _ _ _ hs]
  unfold integralUpTo
  congr 1
  funext r ω x
  simp only [timeWindow,stopField,integrand,block,indicator,mem_Ioc]
  have : 0 ≤ s := bot_le
  split_ifs <;> simp; grind

theorem part_tendsto {f : ℕ → Test} {B : ℝ} (hf : ∀ n, Good (f n))
    (hb : ∀ n z, ‖f n z‖ ≤ B) (hg : Good g)
    (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) (k : ℕ) (T : ℝ≥0) :
    Tendsto (fun n => h.part (hf n) k T) atTop (𝓝 (h.part hg k T)) := by
  let ν := volume.prod (P.prod (volume : Measure ℝ)) (α := ℝ)
  let v (q : Test) := zeroExtendField (timeWindow 0 T
    (stopField (baseStop γ u k) (integrand γ u q)))
  have hv {q : Test} (hq : Good q) : MemLp (v q) 2 ν := timeWindow_memLp (h.stopMem hq k) 0 T
  have hlim : Tendsto (fun n => ∫ p, (v (f n) p - v g p)^2 ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero _ ℝ (μ := ν)]
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * B)^2 * v 1 x ^ 2)
      (fun n => ((hv (hf n)).sub (hv hg)).integrable_sq.1)
      ((hv goodOne).integrable_sq.const_mul _) (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · dsimp only [v]
      rw [stopProduct, stopProduct γ u g, ← sub_mul, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
      refine mul_le_mul_of_nonneg_right (sq_le_sq.mpr ?_) (sq_nonneg _)
      rw [← Real.norm_eq_abs]
      have hbg : ‖g (p.1.toNNReal,p.2.2)‖ ≤ B :=
        le_of_tendsto (hl _).norm (Eventually.of_forall fun n => hb n _)
      exact (norm_sub_le _ _).trans ((add_le_add (hb n _) hbg).trans (by linarith [le_abs_self (2*B)]))
    · dsimp only [v]
      simp only [stopProduct γ u (f _),stopProduct γ u g,← sub_mul,mul_pow]
      simpa using (((hl (p.1.toNNReal,p.2.2)).sub
        (tendsto_const_nhds (x := g (p.1.toNNReal,p.2.2)))).pow 2).mul_const (v 1 p ^ 2)
  suffices Tendsto (fun n => (hv (hf n)).toLp _) atTop (𝓝 ((hv hg).toLp _)) from
    ((closureIntegral W).continuous.tendsto _).comp
      (tendsto_subtype_rng.mpr this :
        Tendsto (fun n => (⟨_,(((predictable_integrand h.predictable γ (hf n).1).stopField
          (h.stopTime k)).timeWindow 0 T).mem_closure (hv (hf n))⟩ :
          (elementarySubspace P F).topologicalClosure)) atTop (𝓝 ⟨_,
            (((predictable_integrand h.predictable γ hg.1).stopField
          (h.stopTime k)).timeWindow 0 T).mem_closure (hv hg)⟩))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hx := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  simp only [Real.sqrt_zero] at hx
  apply hx.congr
  intro n
  have he : ‖(hv (hf n)).toLp _ - (hv hg).toLp _‖ ^ 2 = ∫ p, (v (f n) p - v g p)^2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← MemLp.toLp_sub]
    apply integral_congr_ae
    filter_upwards [((hv (hf n)).sub (hv hg)).coeFn_toLp] with p hp
    simp [hp,sq]
  change Real.sqrt (∫ p, (v (f n) p - v g p)^2 ∂ν) = _
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

include h in
theorem stop_tail (T : ℝ≥0) :
    Tendsto (fun k => P {ω | baseStop γ u k ω < (T : WithTop ℝ≥0)}) atTop (𝓝 0) := by
  let A := fun k => {ω | baseStop γ u k ω < (T : WithTop ℝ≥0)}
  have hm : Antitone A := fun _ _ hkj ω hω =>
    (energyStop_mono (integrand γ u 1) hkj ω).trans_lt hω
  have hs (k) : MeasurableSet (A k) := F.le T _ ((h.stopTime k).measurableSet_lt T)
  have he : P (⋂ k, A k) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h.stopCover] with ω hw
    obtain ⟨k,hk⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
    exact fun hx => hk.not_ge (le_of_lt (mem_iInter.mp hx k))
  have hl := tendsto_measure_iInter_atTop (μ := P) (fun k => (hs k).nullMeasurableSet)
    hm ⟨0,measure_ne_top _ _⟩
  rw [he] at hl
  exact hl

open Classical in
def noise (T : ℝ≥0) (f : Test) (ω : Ω) :=
  if hf : Good f then Real.sqrt 2 * localIntegral W
    (predictable_integrand h.predictable γ hf.1) (h.testLocal hf) T ω else 0

theorem noise_initial (hf : Good f) : h.noise 0 f = 0 := by
  funext ω
  simp [noise,hf,(localIntegral_spec W (predictable_integrand h.predictable γ hf.1)
    (h.testLocal hf)).2.1]

theorem noise_continuous (hf : Good f) (ω : Ω) : Continuous (fun t => h.noise t f ω) := by
  simp only [noise,dite_eq_left hf]
  exact continuous_const.mul ((localIntegral_spec W _ (h.testLocal hf)).1.1 ω)

theorem noise_adapted (hf : Good f) (t : ℝ≥0) : Measurable[F t] (h.noise t f) := by
  unfold noise
  simp only [dite_eq_left hf]
  exact measurable_const.mul (((localIntegral_spec W (predictable_integrand h.predictable γ hf.1)
    (h.testLocal hf)).2.2.1 t).measurable)

theorem noise_part (hf : Good f) (k : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ baseStop γ u k ω →
      h.noise T f ω = Real.sqrt 2 * h.part hf k T ω := by
  filter_upwards [h.part_agrees hf k T] with ω hw ht
  simp only [noise,dite_eq_left hf,hw ht]

theorem noise_add (hf : Good f) (hg : Good g) (T : ℝ≥0) :
    h.noise T (f + g) =ᵐ[P] h.noise T f + h.noise T g := by
  filter_upwards [h.stopCover, ae_all_iff.mpr fun k => h.noise_part hf k T,
    ae_all_iff.mpr fun k => h.noise_part hg k T,
    ae_all_iff.mpr fun k => h.noise_part (hf.add hg) k T,
    ae_all_iff.mpr fun k => Lp.coeFn_add (h.part hf k T) (h.part hg k T)]
    with ω hw h1 h2 h3 h4
  obtain ⟨k,hk⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  rw [Pi.add_apply, h1 k hk.le,h2 k hk.le,h3 k hk.le, h.part_add hf hg _ k T,h4 k,Pi.add_apply,
    mul_add]

theorem noise_zero (T : ℝ≥0) : h.noise T 0 =ᵐ[P] 0 := by
  have hz : Good 0 := ⟨measurable_const,0,fun _ => by simp⟩
  filter_upwards [h.noise_add hz hz T] with ω hw
  simp only [zero_add,Pi.add_apply] at hw
  change h.noise T 0 ω = 0
  linarith

theorem noise_limit {f : ℕ → Test} {B : ℝ} (hf : ∀ n, Measurable (f n))
    (hb : ∀ n z, ‖f n z‖ ≤ B) (hg : Good g)
    (hl : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) (T : ℝ≥0) :
    TendstoInMeasure P (fun n => h.noise T (f n)) atTop (h.noise T g) := by
  have hq (n : ℕ) : Good (f n) := ⟨hf n,B,hb n⟩
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have hp := ENNReal.half_pos hδ.ne'
  obtain ⟨k,hk⟩ := (ENNReal.tendsto_nhds_zero.mp (h.stop_tail T) _ hp).exists
  have hc : Tendsto (fun n => Real.sqrt 2 • h.part (hq n) k T) atTop
      (𝓝 (Real.sqrt 2 • h.part hg k T)) :=
    (h.part_tendsto hq hb hg hl k T).const_smul _
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (tendstoInMeasure_of_tendsto_Lp hc ε hε) _ hp]
    with n hn
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
    ((add_le_add hk hn).trans_eq (ENNReal.add_halves δ)))
  filter_upwards [h.noise_part (hq n) k T,h.noise_part hg k T,
    Lp.coeFn_smul (Real.sqrt 2) (h.part (hq n) k T),
    Lp.coeFn_smul (Real.sqrt 2) (h.part hg k T)] with ω hx hy ex ey
  intro hw
  rcases lt_or_ge (baseStop γ u k ω) (T : WithTop ℝ≥0) with ht|ht
  · exact Or.inl ht
  right
  simpa only [mem_ofPred_eq, ex,ey, Pi.smul_apply,smul_eq_mul,hx ht,hy ht] using hw

theorem noise_block {φ : ℝ → ℝ} {s t T : ℝ≥0} (hs : s ≤ t) (ht : t ≤ T)
    (hφ : IsTest φ) :
    h.noise T (block s t φ) =ᵐ[P]
      h.noise t (fun z => φ z.2) - h.noise s (fun z => φ z.2) := by
  have hb := good_block s t hφ
  obtain ⟨B,hB⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have hp : Good (fun z => φ z.2) :=
    ⟨hφ.1.continuous.measurable.comp measurable_snd,B,fun z => hB _⟩
  filter_upwards [h.stopCover, ae_all_iff.mpr fun k => h.noise_part hb k T,
    ae_all_iff.mpr fun k => h.noise_part hp k t,
    ae_all_iff.mpr fun k => h.noise_part hp k s,
    ae_all_iff.mpr fun k => Lp.coeFn_sub (h.part hp k t) (h.part hp k s)]
    with ω hw h1 h2 h3 h4
  obtain ⟨k,hk⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  have hkt := (WithTop.coe_le_coe.mpr ht).trans hk.le
  have hks := (WithTop.coe_le_coe.mpr hs).trans hkt
  rw [Pi.sub_apply, h1 k hk.le,h2 k hkt,h3 k hks, h.part_block hs ht hb hp k,h4 k,
    Pi.sub_apply,mul_sub]

theorem noise_weak {s t T : ℝ≥0} (hs : s ≤ t) (ht : t ≤ T) {φ : ℝ → ℝ} (hf : IsTest φ) :
    ∀ᵐ ω ∂P, IntegrableOn (drift X φ ω) (Ioc (s:ℝ) (t:ℝ)) volume ∧
      pair (X t ω) φ = pair (X s ω) φ +
        1/2 * (∫ r in Ioc (s:ℝ) (t:ℝ), drift X φ ω r) + h.noise T (block s t φ) ω := by
  obtain ⟨_,hL,he⟩ := h.equation φ hf
  obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  have hp : Good (fun z => φ z.2) :=
    ⟨hf.1.continuous.measurable.comp measurable_snd,B,fun z => hB _⟩
  filter_upwards [he,h.noise_block hs ht hf] with ω hw hn
  obtain ⟨_,_,ha,ea⟩ := hw s
  obtain ⟨_,_,hb,eb⟩ := hw t
  have hsub := hb.mono_set (Ioc_subset_Ioc_left (show 0 ≤ (s : ℝ) from s.val_nonneg))
  refine ⟨hsub, ?_⟩
  have hu : Ioc (0 : ℝ) s ∪ Ioc (s : ℝ) t = Ioc 0 (t : ℝ) := by
    ext r
    have hs0 : 0 ≤ (s : ℝ) := s.val_nonneg
    have hst : (s : ℝ) ≤ (t : ℝ) := hs
    simp only [mem_union,mem_Ioc]
    grind
  have hi := setIntegral_union (s := Ioc (0 : ℝ) s) (t := Ioc (s : ℝ) t)
    (disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1))
    measurableSet_Ioc ha hsub
  rw [hu] at hi
  rw [eb, ea, hi, hn, Pi.sub_apply]
  simp only [noise,dite_eq_left hp]
  ring

include h in
theorem operator (T : ℝ≥0) :
    ∃ J, Operator P X T J ∧ ∀ f, Good f →
      ∃ (hH : PredictableField F (integrand γ u f))
        (hL : LocallySquareIntegrable P (integrand γ u f)),
        J f =ᵐ[P] fun ω => Real.sqrt 2 * localIntegral W hH hL T ω := by
  refine ⟨h.noise T, ⟨h.noise_zero T,fun hf hg => h.noise_add hf hg T,
    fun hf hb hg hl => h.noise_limit hf hb hg hl T,fun {_ _} hs ht {_} hf => h.noise_weak hs ht hf⟩,?_⟩
  intro f hf
  refine ⟨predictable_integrand h.predictable γ hf.1,h.testLocal hf,ae_of_all _ fun ω => ?_⟩
  simp only [noise,dite_eq_left hf]

end RootInput
end Unified.Gaussian

end

namespace Unified.Stable
open Unified.Mild Unified.Gaussian

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

open Unified.Clock
structure RootInput (D : MarkedPRM a P F) (γ : ℝ) (μ : FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  nonneg : 0 ≤ γ
  predictable : Paths.PredictableField F.predictable u
  global_clock : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (a.val*γ) ω p ∂spaceTime T) < ∞
  equation : ∀ f, IsTest f → LocalIdentity D γ μ X u f

omit [F.IsRightContinuous] in
theorem root_input {d : Scheme a.val} (h : MarkedEquation D d γ μ X u) :
    RootInput D 1 μ X (amplitude d γ u) :=
  ⟨zero_le_one,amplitude_pred d γ h.choose.predictable,RootPath.global_clock h,h.choose_spec⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem RootInput.increments (h : RootInput D γ μ X u) (f : ℝ → ℝ) (hf : IsTest f) :
    ∃ I, Compensated D (fun z => markField γ u f z.1 z.2) I ∧ ∀ᵐ ω ∂P, ∀ a t : ℝ≥0, a ≤ t →
      IntegrableOn (drift X f ω) (Ioc (a : ℝ) (t : ℝ)) volume ∧
      pair (X t ω) f = pair (X a ω) f +
        (1/2 : ℝ) * (∫ s in Ioc (a : ℝ) (t : ℝ), drift X f ω s) +
        (I t ω - I a ω) := by
  obtain ⟨_, I, hi, he⟩ := h.equation f hf
  refine ⟨I, hi, ?_⟩
  filter_upwards [he] with ω hw
  intro a t hat
  obtain ⟨_, _, ha, ea⟩ := hw a
  obtain ⟨_, _, ht, et⟩ := hw t
  have hsub := ht.mono_set (Ioc_subset_Ioc_left (show 0 ≤ (a : ℝ) from a.val_nonneg))
  refine ⟨hsub, ?_⟩
  have hu : Ioc (0 : ℝ) a ∪ Ioc (a : ℝ) t = Ioc 0 (t : ℝ) := by
    ext s
    have ha0 : 0 ≤ (a : ℝ) := a.val_nonneg
    have hat' : (a : ℝ) ≤ (t : ℝ) := hat
    simp only [mem_union, mem_Ioc]
    grind
  have hi := setIntegral_union (s := Ioc (0 : ℝ) a) (t := Ioc (a : ℝ) t)
    (disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1))
    measurableSet_Ioc ha hsub
  rw [hu] at hi
  rw [et, ea, hi]
  ring

theorem RootInput.operator (h : RootInput D γ μ X u) (T : ℝ≥0) :
    ∃ J, Mild.Operator P X T J ∧ ∀ f, Good f →
      ∃ I, Compensated D (timeMarkField γ u f) I ∧ J f =ᵐ[P] I T := by
  classical
  have hex (f : Test) : ∃ I, Good f → Compensated D (timeMarkField γ u f) I := by
    by_cases hf : Good f
    · obtain ⟨hm,B,hb⟩ := hf
      obtain ⟨I,hi,_⟩ := (D.exists_compensated_iff (timeMarkField_predictable h.predictable γ hm)).mpr
        (timeMarkField_localCost h.predictable h.nonneg hb h.global_clock)
      exact ⟨I,fun _ ↦ hi⟩
    · exact ⟨0, fun hx ↦ (hf hx).elim⟩
  choose I hi using hex
  have hadd {f g : Test} (hf : Good f) (hg : Good g) :
      I (f + g) T =ᵐ[P] I f T + I g T := by
    have ha := (hi f hf).add (hi g hg)
    have he : timeMarkField γ u f + timeMarkField γ u g = timeMarkField γ u (f+g) := by
      ext z
      simp [timeMarkField,add_mul]
    rw [he] at ha
    filter_upwards [(hi _ (hf.add hg)).unique ha] with ω hw
    exact hw T
  refine ⟨fun f ↦ I f T, ⟨?_,fun hf hg ↦ hadd hf hg,?_,?_⟩,fun f hf ↦ ⟨I f,hi f hf,EventuallyEq.rfl⟩⟩
  · have hz : Good 0 := ⟨measurable_const,0,fun z ↦ by simp⟩
    have he := hadd hz hz
    rw [zero_add] at he
    filter_upwards [he] with ω hw
    exact (add_left_cancel ((add_zero _).trans hw)).symm
  · intro f g B hm hb hg hl
    have hc : LocalCost a P (timeMarkField γ u (fun _ ↦ B)) :=
      timeMarkField_localCost h.predictable
        h.nonneg
        (fun _ ↦ le_rfl) h.global_clock
    refine Compensated.dominated (fun n ↦ hi (f n) ⟨hm n,B,hb n⟩) (hi g hg) hc ?_ ?_ T
    · intro n z
      simp only [timeMarkField,abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hb n _).trans (le_abs_self _)) (abs_nonneg _)) (abs_nonneg _)
    · intro z
      exact ((hl (z.2.1,z.2.2.1)).mul tendsto_const_nhds).mul tendsto_const_nhds
  · intro s t hst ht f hf
    obtain ⟨L,hL,he⟩ := h.increments f hf
    filter_upwards [he,(hi _ (good_block s t hf)).unique (hL.block hst)] with ω hw heq
    have ha := heq T
    rw [min_eq_left ht,min_eq_left (hst.trans ht)] at ha
    rw [ha]
    exact hw s t hst

end Unified.Stable

namespace Unified.Conv.RootPath
open SheTheorem
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α : Stable.Index} {D : Stable.MarkedPRM α P F} {W : WhiteNoise P F}
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {γ : ℝ} {c : Scheme 2} {d : Scheme α.val} {T : ℝ≥0}
    {ι : Type*} {b : HilbertBasis ι ℝ Space} {M : ℝ≥0 → Ω → Space}

theorem white_pair (h : WhiteEquation W c γ μ X u)
    (j : Tail.Walsh W b (integrand_pred (amplitude_pred c γ h.choose.predictable) T 1)
      (gaussian_clock h T) M) (G : Mild.Source) :
    ∀ᵐ ω ∂P, (∫ s in Ioc (0:ℝ) T, G.observe u ω s) =
      inner ℝ (test G) (init T μ + M T ω) := by
  obtain ⟨J,op,hJ⟩ := (Gaussian.root_input W h).operator T
  obtain ⟨hg,hd⟩ := op.weak_duality_root h.choose G
  obtain ⟨hp,hl,hu⟩ := hJ (G.potential T) hg
  have hj := j.scalarize (test G)
  rw [integrand_pair] at hj
  obtain ⟨hp',hl',he⟩ := hj
  filter_upwards [he,hd,hu] with ω hw hx hu'
  rw [inner_add_right,init_pair,hw T,hx.2,hu']
  rfl

theorem marked_pair (h : MarkedEquation D d γ μ X u)
    (j : Tail.Jump b D (integrand T 1 (amplitude d γ u)) 0 T univ M)
    (G : Mild.Source) :
    ∀ᵐ ω ∂P, (∫ s in Ioc (0:ℝ) T, G.observe u ω s) =
      inner ℝ (test G) (init T μ + M T ω) := by
  obtain ⟨J,op,hJ⟩ := (Stable.root_input h).operator T
  obtain ⟨hg,hd⟩ := op.weak_duality_root h.choose G
  obtain ⟨I,hi,hu⟩ := hJ (G.potential T) hg
  have hj := j.scalarize (integrand_pred (amplitude_pred d γ h.choose.predictable) T 1)
    MeasurableSet.univ (stable_clock h T) (test G)
  rw [jump_field] at hj
  filter_upwards [hd,hu,hi.unique hj] with ω hw hu' he
  rw [hw.2,hu',he T,inner_add_right,init_pair]
  rfl

theorem white_mild (h : WhiteEquation W c γ μ X u) (T : ℝ≥0) :
    ∃ M, Tail.Walsh W basis (integrand_pred (amplitude_pred c γ h.choose.predictable) T 1)
        (gaussian_clock h T) M ∧
      ∀ᵐ ω ∂P, Integrable (field T u ω) volume ∧ Represents T μ u M ω := by
  obtain ⟨M,j⟩ := gaussian_exists h basis T
  exact ⟨M,j,((field_integrable h.choose).mono fun _ hw => hw T).and
    (represents h.choose (white_pair h j))⟩

theorem marked_mild (h : MarkedEquation D d γ μ X u) (T : ℝ≥0) :
    ∃ M, Tail.Jump basis D (integrand T 1 (amplitude d γ u)) 0 T univ M ∧
      ∀ᵐ ω ∂P, Integrable (field T u ω) volume ∧ Represents T μ u M ω := by
  obtain ⟨M,j⟩ := stable_exists h basis T
  exact ⟨M,j,((field_integrable h.choose).mono fun _ hw => hw T).and
    (represents h.choose (marked_pair h j))⟩

end Unified.Conv.RootPath
