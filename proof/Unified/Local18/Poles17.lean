import Unified.Local18.Root17
import Unified.HolderInterior
import Unified.HolderDrivers
import Unified.ResolveSemigroup
import Unified.HolderTrace
import Unified.RenewBlock
import Unified.MildIdentities
import Unified.TailProjected

/-! Scoped reuse from group 17 at 0e12affbc: PoleCost, WhiteCost, WhitePole, JumpCost, JumpRoot, and the arbitrary-time projection lemmas of PoleCenter and ActualHeat. -/

/-! Arbitrary positive lag ε. The shifted cut extends to D+ε, and
the kernel is bounded by the lag on the whole interval. We use the
source absorption estimate from Regular.uniform_costs before taking
any supremum over lags. -/
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local18.Reuse17.Poles
open Regular HeatStart Shift Shift.Endpoint Clock Mild

variable {D : ℝ≥0} {a j q : ℝ} {C : ℝ≥0∞}

theorem pole_mass (D : ℝ≥0) {ε : ℝ} (he : 0 < ε) (ha : 1 ≤ a) (ha2 : a ≤ 2) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ x,
      (∫⁻ p, smoothWeight D a ε x p ∂spaceTime D) ≤ K := by
  refine ⟨_,cut_finite (show (0:ℝ) < (D:ℝ)+ε by positivity) ha ha2,fun x => ?_⟩
  rw [Conv.spaceTime_eq]
  refine le_trans (lintegral_mono_ae ?_) ((setLIntegral_le_lintegral _ _).trans_eq
    (lintegral_sub_left_eq_self (cut ((D:ℝ)+ε) a) ((D:ℝ)+ε,x)))
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  have ht : p.1.toNNReal ∈ Ioc 0 D :=
    ⟨Real.toNNReal_pos.mpr hp.1,Real.toNNReal_le_iff_le_coe.mpr hp.2⟩
  have hx : (D:ℝ)+ε-p.1 ≤ (D:ℝ)+ε := sub_le_self _ hp.1.le
  simp only [smoothWeight,onTime,indicator_of_mem ht,MildKernel.φ,Real.coe_toNNReal _ hp.1.le,
    div_one,abs_of_nonneg (heatKernel_nonneg _ _),cut,Prod.fst_sub,ite_eq_left hx,kernel,Prod.snd_sub,
    le_refl]

theorem pole_cost {ε : ℝ} (heps : 0 < ε) (hD : 0 < D) (ha : 1 < a) (ha2 : a ≤ 2)
    (hj : 1 ≤ j) (hj2 : j ≤ 2) (hjq : j < q) (hC : C < ∞) (L : ℕ) :
    ∃ Z : ℝ≥0∞, Z < ∞ ∧ ∀ {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m} [F.IsComplete P]
      {u : Paths.Field Ω} {τ : Ω → WithTop ℝ≥0} {X : Paths.Process Ω}
      {ξ : Ω → FiniteMeasure ℝ},
      RandomPaths P F a ξ X u → Fixed X P → Q ≪ P →
      (∀ᵐ ω ∂Q, ((ξ ω).mass : ℝ) ≤ L) →
      (∫⁻ p, source Q τ u j D p) < ∞ → IsStoppingTime F τ →
      ValueBound Q τ ξ X u D a j q C → ∀ x, (∫⁻ p, smoothWeight D a ε x p * moment Q τ u j p ∂Clock.spaceTime D) ≤ Z := by
  have hk := cut_finite (show (0:ℝ) < (D:ℝ)+2 by positivity) ha.le ha2
  obtain ⟨d,hd,hd',he⟩ := small_slope hC hk
  let U := (2:ℝ≥0∞)^(j-1)
  have hU : U < ∞ := ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hj) (by simp)
  obtain ⟨B,hB,hb⟩ := small_power (zero_lt_one.trans_le hj) hjq hd hd' hU
  obtain ⟨M,b,hM,hb',hm⟩ := heatSource_bound hD hj hj2 L
  have he' := ENNReal.mul_lt_top hd' hC
  obtain ⟨A,hA,habs⟩ := holder_absorb (NNReal.coe_pos.mpr hD) ha.le ha2
    (ENNReal.add_lt_top.mpr ⟨hB,he'⟩) (ENNReal.mul_lt_top hU hM) he' he
    (b:=fun δ => U*b δ) (fun δ hδ => ENNReal.mul_lt_top hU (hb' δ hδ))
  let E := ENNReal.ofReal (Real.sqrt ε)⁻¹ ^ a
  have hE : E < ∞ := ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans ha).le ENNReal.ofReal_ne_top
  obtain ⟨J,hJ,hj'⟩ := pole_mass D heps ha.le ha2
  refine ⟨E*A + A*J,by finiteness,?_⟩
  intro Ω m P Q _ _ F _ u τ X ξ h hf hQ hL hi hτ hv x
  have hg : Measurable (source Q τ u j D) := source_measurable h.predictable hτ _ _
  obtain ⟨hs,hsM,hsb⟩ := hm Q ξ (h.initial_measurable.mono (F.le 0) le_rfl) hL
  have hU' : Measurable (fun p => U * heatSource Q ξ D j p) := measurable_const.mul hs
  obtain ⟨R,hr,hrA,hrG,_⟩ := habs _ _ hg hU' hi
    (by rw [lintegral_const_mul _ hs]; exact mul_le_mul_right hsM _)
    (fun δ hδ => (hsb δ hδ).mono fun p hh hl hu => mul_le_mul_right (hh hl hu) _)
    (source_inequality h hf hQ ha.le ha2 hj hC hi hτ hv hd' hb)
  have hR : (∫⁻ p, R p ∂spaceTime D) ≤ A := by
    rw [Conv.spaceTime_eq]
    exact (setLIntegral_le_lintegral _ _).trans hrA
  refine le_trans (b := ∫⁻ p, E*R p + A*smoothWeight D a ε x p ∂spaceTime D)
    (lintegral_mono_ae ?_) ?_
  · rw [Conv.spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    have ht : p.1.toNNReal ∈ Ioc 0 D :=
      ⟨Real.toNNReal_pos.mpr hp.1,Real.toNNReal_le_iff_le_coe.mpr hp.2⟩
    have w : smoothWeight D a ε x p ≤ E := by
      simp only [smoothWeight,onTime,indicator_of_mem ht,MildKernel.φ,
        Real.coe_toNNReal _ hp.1.le,div_one,abs_of_nonneg (heatKernel_nonneg _ _)]
      exact kernel_le (p:=((D:ℝ)+ε-p.1,x-p.2)) heps (zero_lt_one.trans ha).le
        (show ε ≤ (D:ℝ)+ε-p.1 by linarith [hp.2])
    have g := hrG p
    rw [source,indicator_of_mem hp] at g
    rw [mul_comm]
    refine (mul_le_mul_left g _).trans ?_
    rw [add_mul,add_comm,mul_comm (R p)]
    exact add_le_add_left (mul_le_mul_left w _) _
  rw [lintegral_add_left (show Measurable (fun p => E*R p) from measurable_const.mul hr),
    lintegral_const_mul _ hr,lintegral_const_mul' _ _ hA.ne]
  exact add_le_add (mul_le_mul_right hR _) (mul_le_mul_right (hj' x) _)

end Unified.Local18.Reuse17.Poles
end

/- Adapted from Local18/PoleClock.lean at fe550e5f4 for all positive lags. -/

/-! Remove the energy stops for the actual Gaussian coefficient.
The moment constant here may depend on the initial mass. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified.Gaussian Unified.Regular Unified.Shift Unified.Mild Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18.Reuse17.Poles
local notation "FM" => FiniteMeasure ℝ
universe v

variable {S : ℝ≥0} {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

def poleField (S : ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) (ε x : ℝ) :=
  integrand γ u (onTime S (MildKernel.φ ((S:ℝ)+ε) x))

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem clock_unstop {a : ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ} {τ : ℕ → Ω → WithTop ℝ≥0}
    (mh : PredictableField F H) (ht : ∀ n, IsStoppingTime F (τ n))
    (cov : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (S : WithTop ℝ≥0) ≤ τ n ω)
    {p : ℝ} {K : ℝ≥0∞} (bound : ∀ n,
      (∫⁻ ω, Tail.clock a 0 S (stopField (τ n) H) ω ^ p ∂P) ≤ K) :
    (∫⁻ ω, Tail.clock a 0 S H ω ^ p ∂P) ≤ K := by
  let Z := fun n ω => Tail.clock a 0 S (stopField (τ n) H) ω ^ p
  have mz (n : ℕ) : Measurable (Z n) :=
    (Tail.Pred.clock (F := F) (mh.stopField (ht n)) a 0 S).pow_const p
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u := atTop) mz).trans
    (liminf_le_of_frequently_le (Eventually.of_forall bound).frequently))
  filter_upwards [cov] with ω hω
  have e : Tendsto (fun n => Z n ω) atTop (𝓝 (Tail.clock a 0 S H ω ^ p)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    unfold Z
    congr 1
    unfold Tail.clock
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    have a : 0 < t.toNNReal := Real.toNNReal_pos.mpr h.1
    have b : (t.toNNReal : WithTop ℝ≥0) ≤ τ n ω := by
      refine le_trans ?_ hn
      exact WithTop.coe_le_coe.mpr ((Real.toNNReal_le_iff_le_coe).mpr h.2)
    simp only [stopField, ite_eq_left (And.intro a b)]
  exact e.liminf_eq.ge

theorem white_pole_clock (h : Gaussian.Solution W γ μ X u) {ε : ℝ}
    (hS : 0 < S) (he : 0 < ε) (x : ℝ) :
    (∫⁻ ω, Tail.clock 2 0 S (poleField S γ u ε x) ω ^ ((2/γ)/2) ∂P) < ∞ := by
  have h' := (white_start_iff.mp h).2
  have hg := h.admissible
  have pg : 0 < γ := by linarith [hg.1]
  obtain ⟨hq,H,hH,hH',_⟩ := white_exponents hg
  obtain ⟨C,hC,hc⟩ := white_cond_estimates.{v} (D := S) hg hS hH hH'
  obtain ⟨L,hL⟩ := exists_nat_gt (μ.mass:ℝ)
  obtain ⟨Z,hZ,hz⟩ := pole_cost (D := S) he hS (by norm_num : (1:ℝ) < 2)
    le_rfl (by norm_num) le_rfl hq hC L
  obtain ⟨τ, ht, _, fin, cov⟩ := event_stops h'.1.paths.predictable
    h'.1.paths.initial_measurable (by norm_num : (0:ℝ) ≤ 2) (square_budget h'.1)
    (B := univ) MeasurableSet.univ (by simp) S
  rw [cond_univ] at fin cov
  obtain ⟨K,hK,hk⟩ := pole_mass S he (by norm_num : (1:ℝ) ≤ 2) le_rfl
  have hf := MildKernel.good_onTime (T := S) (r := (S:ℝ)+ε)
    (lt_add_of_pos_right (S:ℝ) he) x
  have base := hk x
  simp only [smoothWeight, div_one] at base
  refine lt_of_le_of_lt (clock_unstop (a := 2) (predictable_integrand h.paths.predictable γ hf.1)
    ht cov ?_) (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg
      (by linarith : 0 ≤ (2/γ)/2-1) hK.ne) hZ)
  intro n
  have hv : ValueBound P (τ n) (fun _ => μ) X u S 2 2 (2/γ) C := by
    simpa only [cond_univ] using
      (hc h'.1 (B := univ) MeasurableSet.univ (by simp) (ht n) (by simp)).1
  have cost := (hz h'.1.paths h'.2 Measure.AbsolutelyContinuous.rfl
    (ae_of_all _ fun _ => hL.le) (fin n) (ht n) hv) x
  simp only [smoothWeight, div_one] at cost
  exact (white_clock_bound h.paths.predictable (ht n) hf.1 pg hg.2 rfl S hK base).trans
    (mul_le_mul_right cost _)

end Unified.Local18.Reuse17.Poles
end

/- Adapted from Local18/PoleMartingale.lean at fe550e5f4 for all positive lags. -/

/-! At any fixed positive lag the stochastic heat test is globally
square-integrable. In particular its stopped versions are restrictions
of one true martingale on the original filtered space. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified.Gaussian Unified.Regular Unified.Shift Unified.Mild Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18.Reuse17.Poles
local notation "FM" => FiniteMeasure ℝ
universe v

variable {S : ℝ≥0} {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem white_pole_energy (h : Gaussian.Solution W γ μ X u) {ε : ℝ}
    (hS : 0 < S) (he : 0 < ε) (x : ℝ) :
    (∫⁻ ω, Tail.clock 2 0 S (poleField S γ u ε x) ω ∂P) < ∞ := by
  let f := Tail.clock 2 0 S (poleField S γ u ε x)
  have hq : (1:ℝ) ≤ (2/γ)/2 := by linarith [(white_exponents h.admissible).1]
  refine lt_of_le_of_lt (lintegral_mono (g := fun ω => 1 + f ω ^ ((2/γ)/2)) ?_) ?_
  · intro ω
    rcases le_total (f ω) 1 with lo | hi
    · exact lo.trans le_self_add
    have a : f ω ≤ f ω ^ ((2/γ)/2) := by
      simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le hi hq
    exact a.trans le_add_self
  rw [lintegral_add_left measurable_const]
  exact ENNReal.add_lt_top.mpr ⟨by simp,white_pole_clock h hS he x⟩

theorem white_pole_mem (h : Gaussian.Solution W γ μ X u) {ε : ℝ}
    (hS : 0 < S) (he : 0 < ε) (x : ℝ) :
    MemLp (zeroExtendField (poleField S γ u ε x)) 2 (volume.prod (P.prod volume)) := by
  have hf := MildKernel.good_onTime (T := S) (r := (S:ℝ)+ε)
    (lt_add_of_pos_right (S:ℝ) he) x
  have mh : PredictableField F (poleField S γ u ε x) :=
    predictable_integrand h.paths.predictable γ hf.1
  have mm := mh.measurable_zeroExtend
  rw [memLp_two_iff_integrable_sq mm.aestronglyMeasurable]
  refine ⟨(mm.pow_const 2).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  rw [mh.totalEnergy_eq]
  refine lt_of_eq_of_lt (lintegral_congr ?_) (white_pole_energy h hS he x)
  intro ω
  rw [Tail.clock, NNReal.coe_zero, ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ Ioc (0:ℝ) (S:ℝ)
  · rw [indicator_of_mem hs]
    simp only [zeroExtendField, ite_eq_left hs.1.le, eNorm_pow, ENNReal.rpow_two]
  rw [indicator_of_notMem hs]
  have hn : s.toNNReal ∉ Ioc (0:ℝ≥0) S := fun ht =>
    hs ⟨Real.toNNReal_pos.mp ht.1,Real.toNNReal_le_iff_le_coe.mp ht.2⟩
  simp [zeroExtendField, poleField, integrand, onTime, hn]

theorem pole_martingale (h : Gaussian.Solution W γ μ X u) {ε : ℝ}
    (hS : 0 < S) (he : 0 < ε) (x : ℝ) (p : PredictableField F (poleField S γ u ε x))
    (l : LocallySquareIntegrable P (poleField S γ u ε x)) :
    Martingale (localIntegral W p l) F P := by
  have hf := white_pole_mem h hS he x
  obtain ⟨Y,hy,eq,cont⟩ := exists_continuous_integral_martingale W p hf
  have e := localIntegral_eq_continuous_version W p l hf cont
    (fun t => (eq t).trans (integralProcess_ae W p hf t).symm)
  exact hy.congr (localIntegral_spec W p l).2.2.1 (fun t => e.mono fun _ hω => (hω t).symm)

omit m in
theorem pole_restrict {ε : ℝ} {t : ℝ≥0} (ht : t ≤ S) (x : ℝ) (γ : ℝ) (u : Paths.Field Ω) :
    integrand γ u (onTime t (MildKernel.φ ((S:ℝ)+ε) x)) =
      stopField (fun _ => (t : WithTop ℝ≥0)) (poleField S γ u ε x) := by
  funext s ω y
  simp only [stopField, WithTop.coe_le_coe, poleField, integrand, onTime]
  by_cases h : s ∈ Ioc (0:ℝ≥0) t
  · rw [ite_eq_left (show 0 < s ∧ s ≤ t from h),indicator_of_mem h,
      indicator_of_mem (show s ∈ Ioc (0:ℝ≥0) S from ⟨h.1,h.2.trans ht⟩)]
  rw [ite_eq_right (show ¬ (0 < s ∧ s ≤ t) from h),indicator_of_notMem h,zero_mul]

theorem white_backward_pole (h : Gaussian.Solution W γ μ X u) {ε : ℝ}
    (hS : 0 < S) (he : 0 < ε) (x : ℝ) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M F P ∧
      ∀ t : ℝ≥0, t ≤ S → ∀ᵐ ω ∂P, evolve (X t ω) ((S:ℝ)+ε-t) x = M t ω := by
  have ht : (S:ℝ) < (S:ℝ)+ε := by simpa using he
  obtain ⟨p,l,_⟩ := h.smoothed S ht x
  have hm := pole_martingale h hS he x p l
  refine ⟨_,(martingale_const F P (evolve μ ((S:ℝ)+ε) x)).add (hm.smul (Real.sqrt 2)),?_⟩
  intro t h1
  obtain ⟨q,k,eq⟩ := h.smoothed t ((NNReal.coe_le_coe.mpr h1).trans_lt ht) x
  have stop := stopped_local W p l (τ := fun _ => t) (isStoppingTime_const _ _) q k
    (pole_restrict h1 x γ u)
  filter_upwards [eq,stop] with ω hω hs
  rw [hω,hs t,min_self]
  rfl

end Unified.Local18.Reuse17.Poles
end

/- Adapted from Local18/JumpPole.lean at fe550e5f4 for all positive lags. -/

/-! For an α-stable driver the quantity controlled here is the
first moment of the α-clock, not the square energy. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified.Gaussian Unified.Regular Unified.Shift Unified.Mild Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18.Reuse17.Poles
local notation "FM" => FiniteMeasure ℝ
universe v

variable {S : ℝ≥0} {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {b : Stable.Index} {N : Stable.MarkedPRM b P F} {γ : ℝ}
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem jump_pole_clock (h : Stable.LocalSolution N γ μ X u) {ε : ℝ}
    (hS : 0 < S) (he : 0 < ε) (x : ℝ) :
    (∫⁻ ω, Tail.clock b.val 0 S (poleField S γ u ε x) ω ∂P) < ∞ := by
  have h' := (jump_start_iff.mp h).2
  have hg := h'.1.admissible
  have pb := zero_lt_one.trans b.property.1
  have pg := (div_pos zero_lt_one pb).trans_le hg.1
  obtain ⟨_,q,H,hq,hjq,hqa,_,_,_⟩ := stable_exponents b hg
  obtain ⟨r,hqr,hra⟩ := exists_between hqa
  have hj : 1 ≤ b.val * γ := by
    rw [mul_comm]
    exact (div_le_iff₀ pb).mp hg.1
  obtain ⟨C,hC,hc⟩ := jump_cond_estimates.{v} (H := H) S hg (hq.trans hqr.le) hra
  obtain ⟨L,hL⟩ := exists_nat_gt (μ.mass:ℝ)
  obtain ⟨Z,hZ,hz⟩ := pole_cost (D := S) he hS b.property.1 b.property.2.le hj
    ((hjq.trans hqa.le).trans b.property.2.le) (hjq.trans_lt hqr) hC L
  obtain ⟨τ,ht,_,fin,cov⟩ := event_stops h'.1.paths.predictable
    h'.1.paths.initial_measurable (zero_le_one.trans hj) h'.1.global_clock
    (B := univ) MeasurableSet.univ (by simp) S
  rw [cond_univ] at fin cov
  have hf := MildKernel.good_onTime (T := S) (r := (S:ℝ)+ε)
    (lt_add_of_pos_right (S:ℝ) he) x
  have bound (n : ℕ) :
      (∫⁻ ω, Tail.clock b.val 0 S (stopField (τ n) (poleField S γ u ε x)) ω ^ (1:ℝ) ∂P) ≤ Z := by
    have hv : ValueBound P (τ n) (fun _ => μ) X u S b.val (b.val*γ) r C := by
      simpa only [cond_univ] using
        (hc h'.1 (B := univ) MeasurableSet.univ (by simp) (ht n) (by simp)).1
    have cost := (hz h'.1.paths h'.2 Measure.AbsolutelyContinuous.rfl
      (ae_of_all _ fun _ => hL.le) (fin n) (ht n) hv) x
    simp only [ENNReal.rpow_one,poleField]
    rw [stopped_clock_mean h.paths.predictable (ht n) pg.le pb hf.1]
    simpa only [smoothWeight,div_one] using cost
  have limit := clock_unstop (predictable_integrand h.paths.predictable γ hf.1) ht cov bound
  simpa only [poleField,ENNReal.rpow_one] using limit.trans_lt hZ

end Unified.Local18.Reuse17.Poles
end

/- Adapted from Local18/JumpWindow.lean at fe550e5f4 for all positive lags. -/

/-! The full root moment for every horizon supplies the pinned
Local16.True martingale theorem. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18.Reuse17.Poles
local notation "FM" => FiniteMeasure ℝ
universe v

variable {S : ℝ≥0} {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

open Stable Mild Gaussian
variable {b : Stable.Index} {N : MarkedPRM b P F} {γ : ℝ} {u : Paths.Field Ω}

omit m in
theorem pole_clock_le (b : Stable.Index) (γ : ℝ) (u : Paths.Field Ω) (ε x : ℝ)
    (T : ℝ≥0) (ω : Ω) :
    amplitudeClock b (fun ω s y => poleField S γ u ε x s ω y) 0 T ω ≤
      Tail.clock b.val 0 S (poleField S γ u ε x) ω := by
  rw [← amplitudeClock_eq]
  let f := fun s => ∫⁻ y, ‖poleField S γ u ε x s ω y‖ₑ ^ b.val
  let ν := (volume : Measure ℝ).comap NNReal.toReal
  change (∫⁻ s in Ioc 0 T, f s ∂ν) ≤ ∫⁻ s in Ioc 0 S, f s ∂ν
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_mono
  intro s
  by_cases h : s ∈ Ioc 0 T
  · rw [indicator_of_mem h]
    by_cases k : s ∈ Ioc (0:ℝ≥0) S
    · rw [indicator_of_mem k]
    rw [indicator_of_notMem k]
    simp [f,poleField,integrand,onTime,k,ENNReal.zero_rpow_of_pos (zero_lt_one.trans b.property.1)]
  rw [indicator_of_notMem h]
  exact bot_le

variable [F.IsComplete P] [F.IsRightContinuous]

theorem jump_pole_root (h : LocalSolution N γ μ X u) {ε : ℝ}
    (hS : 0 < S) (he : 0 < ε) (x : ℝ) (T : ℝ≥0) :
    (∫⁻ ω, amplitudeClock b (fun ω s y => poleField S γ u ε x s ω y) 0 T ω ^ (1/b.val) ∂P) < ∞ := by
  have hp := zero_lt_one.trans b.property.1
  refine lt_of_le_of_lt (b := ∫⁻ ω, 1 + Tail.clock b.val 0 S (poleField S γ u ε x) ω ∂P)
    (lintegral_mono ?_) ?_
  · intro ω
    have hl := pole_clock_le (S:=S) b γ u ε x T ω
    rcases le_total (amplitudeClock b (fun ω s y => poleField S γ u ε x s ω y) 0 T ω) 1
      with low | high
    · exact (ENNReal.rpow_le_one low (one_div_nonneg.mpr hp.le)).trans le_self_add
    have e := ENNReal.rpow_le_rpow_of_exponent_le high ((div_le_one hp).mpr b.property.1.le)
    rw [ENNReal.rpow_one] at e
    exact e.trans (hl.trans le_add_self)
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact ENNReal.add_lt_top.mpr ⟨by simp,jump_pole_clock h hS he x⟩

theorem jump_restrict {ε x : ℝ} {t : ℝ≥0} (ht : t ≤ S) {I J : ℝ≥0 → Ω → ℝ}
    (hi : Compensated N (timeMarkField γ u (onTime S (MildKernel.φ ((S:ℝ)+ε) x))) I)
    (hj : Compensated N (timeMarkField γ u (onTime t (MildKernel.φ ((S:ℝ)+ε) x))) J) :
    J t =ᵐ[P] I t := by
  have h := hi.sub (hi.after t)
  have e : timeMarkField γ u (onTime S (MildKernel.φ ((S:ℝ)+ε) x)) -
      (futureSet t univ).indicator (timeMarkField γ u (onTime S (MildKernel.φ ((S:ℝ)+ε) x))) =
      timeMarkField γ u (onTime t (MildKernel.φ ((S:ℝ)+ε) x)) := by
    funext z
    simp only [Pi.sub_apply,indicator,mem_ofPred_eq,futureSet,mem_univ,and_true,timeMarkField,
      onTime,mem_Ioc]
    by_cases hs : t < z.2.1
    · simp [hs,not_le.mpr hs]
    simp [hs,le_of_not_gt hs,(le_of_not_gt hs).trans ht]
  rw [e] at h
  filter_upwards [hj.unique h] with ω hw
  simpa only [Pi.sub_apply,min_self,sub_self,sub_zero] using hw t

end Unified.Local18.Reuse17.Poles
end

/-! Integrability and centering under the solution's own filtration.
The root-clock transfer is applied to the original compensated integral. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local18.Reuse17.Physical
open Poles
local notation "FM" => FiniteMeasure ℝ

universe v
variable {S : ℝ≥0} {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ b d : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

theorem jump_pole_martingale (sol : Stable.LocalSolution D γ μ X u) (hS : 0 < S) (hd : 0 < d)
    (x : ℝ) {I : ℝ≥0 → Ω → ℝ}
    (hi : Stable.Compensated D (Stable.timeMarkField γ u (Mild.onTime S
      (MildKernel.φ ((S:ℝ)+d) x))) I) : Martingale I F P :=
  Root16.root_martingale (H := fun ω s y => poleField S γ u d x s ω y)
    hi (jump_pole_root sol hS hd x)

theorem jump_backward_pole (sol : Stable.LocalSolution D γ μ X u) (hS : 0 < S) (hd : 0 < d) (x : ℝ) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M F P ∧
      ∀ t : ℝ≥0, t ≤ S → ∀ᵐ ω ∂P, HeatStart.evolve (X t ω) ((S:ℝ)+d-t) x = M t ω := by
  have ht : (S:ℝ) < (S:ℝ)+d := by simpa using hd
  obtain ⟨I,hi,_⟩ := sol.smoothed S ht x
  have hm := jump_pole_martingale sol hS hd x hi
  refine ⟨_,(martingale_const F P (HeatStart.evolve μ ((S:ℝ)+d) x)).add hm,?_⟩
  intro t h1
  obtain ⟨J,hj,eq⟩ := sol.smoothed t ((NNReal.coe_le_coe.mpr h1).trans_lt ht) x
  filter_upwards [eq,jump_restrict h1 hi hj] with ω hω hs
  rw [hω,hs]
  rfl

end Unified.Local18.Reuse17.Physical
end

/-! Deterministic-time heat projection under the original filtration.
The terminal time is a+d. Its residual variance is r, with no upper
bound on any of the three time parameters. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local18.Reuse17.Physical
open Poles
local notation "FM" => FiniteMeasure ℝ

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ b d : ℝ} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {W : WhiteNoise P F} {a : Stable.Index} {D : Stable.MarkedPRM a P F}

def heatProjection (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω) : Prop :=
  ∀ a d r z : ℝ, 0 ≤ a → 0 < d → 0 < r →
    let f := fun w => HeatStart.evolve (X (a+d).toNNReal w) r z
    Integrable f P ∧ P[f | F a.toNNReal] =ᵐ[P] fun w =>
      HeatStart.evolve (X a.toNNReal w) (d+r) z

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem projection_of_poles
    (pole : ∀ S : ℝ≥0, 0 < S → ∀ r : ℝ, 0 < r → ∀ z : ℝ,
      ∃ M : ℝ≥0 → Ω → ℝ, Martingale M F P ∧
        ∀ t : ℝ≥0, t ≤ S → ∀ᵐ ω ∂P, HeatStart.evolve (X t ω) ((S:ℝ)+r-t) z = M t ω) :
    heatProjection P F X := by
  intro a d r z ha hd hr
  let S := (a+d).toNNReal
  have ht : 0 < a+d := by linarith
  have hs : 0 < S := Real.toNNReal_pos.mpr ht
  have le : a.toNNReal ≤ S := Real.toNNReal_mono (by linarith)
  obtain ⟨M,hm,eq⟩ := pole S hs r hr z
  have et := eq S le_rfl
  have ea := eq a.toNNReal le
  rw [show (S:ℝ)+r-S=r by ring] at et
  have time : (S:ℝ)+r-(a.toNNReal:ℝ) = d+r := by
    rw [show (S:ℝ)=a+d from Real.coe_toNNReal _ ht.le,Real.coe_toNNReal _ ha]
    ring
  rw [time] at ea
  have e : (fun w => HeatStart.evolve (X S w) r z) =ᵐ[P] M S := et
  have f : (fun w => HeatStart.evolve (X a.toNNReal w) (d+r) z) =ᵐ[P] M a.toNNReal := ea
  exact ⟨(hm.integrable S).congr e.symm,
    (condExp_congr_ae e).trans ((hm.condExp_ae_eq le).trans f.symm)⟩

theorem white_projection (sol : Gaussian.Solution W γ μ X u) : heatProjection P F X :=
  projection_of_poles fun _ ht _ hr z => white_backward_pole sol ht hr z

theorem jump_projection (sol : Stable.LocalSolution D γ μ X u) : heatProjection P F X :=
  projection_of_poles fun _ ht _ hr z => jump_backward_pole sol ht hr z

end Unified.Local18.Reuse17.Physical
end
