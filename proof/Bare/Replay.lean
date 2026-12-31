import Actual.Weak

-- GaussianClock
open MeasureTheory SheTheorem Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Gaussian
open Unified.Clock

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {γ C : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem WeakSolution.local_budget (h : WeakSolution W γ μ X u) (hC : 0 ≤ C)
    (L R : ℕ) (T : ℝ≥0) (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C) :
    ∃ A : Ω → ℝ≥0∞, AEMeasurable A P ∧
      (∫⁻ ω, A ω ∂P) ≤ ENNReal.ofReal (cap C T L ^ 2) ∧
      ∀ᵐ ω ∂P, Below (fun s => X s ω) T L →
        (∫⁻ p in {p : ℝ × ℝ | |p.2| ≤ (R : ℝ)}, power u (2*γ) ω p ∂spaceTime T) ≤ A ω := by
  have ht : IsTest (test R) := test_smooth R
  obtain ⟨_,hL,he⟩ := h.equation _ ht
  let H := integrand γ u (fun p => test R p.2)
  have hH : PredictableField F H := predictable_integrand h.paths.predictable γ
    (ht.1.continuous.measurable.comp measurable_snd)
  obtain ⟨A,hm,hb,ha⟩ := walsh_clock W hH hL (cap_pos hC T L) T
  refine ⟨A,hm,hb,?_⟩
  filter_upwards [ha,he,h.paths.initial] with ω haw hew hinit
  intro low
  have hγ : 0 ≤ γ := le_trans (by norm_num) h.admissible.1
  refine (energy_core hγ u h.paths.predictable ω T R).trans (haw ?_)
  intro t ht'
  apply noise_lt_cap (ω := ω) hC hd ht' low
  rw [hinit]
  exact (hew t).2.2.2

theorem WeakSolution.clock (h : WeakSolution W γ μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (∫⁻ p, power u (2*γ) ω p ∂spaceTime T) < ∞ := by
  obtain ⟨C,hC,hd⟩ := test_second_bound
  have hb (R : ℕ) (y : ℝ) : ‖deriv (deriv (test R)) y‖ ≤ C := by
    refine (hd R y).trans (div_le_self hC ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  choose A hm he hc using fun L R => h.local_budget hC L R T (hb R)
  refine finite_of_local_bounds T u (2*γ) h.paths.cadlag
    (ae_of_all _ fun ω => (measurable_power h.paths.predictable _ ω).aemeasurable)
    A hm (fun L => ⟨_, ENNReal.ofReal_lt_top, Eventually.of_forall (he L)⟩) ?_
  filter_upwards [ae_all_iff.mpr (fun L => ae_all_iff.mpr (hc L))] with ω hw
  exact fun L low => Eventually.of_forall (fun R => hw L R low)

theorem WeakSolution.global_clock (h : WeakSolution W γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (2*γ) ω p ∂spaceTime T) < ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => h.clock n)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  refine lt_of_le_of_lt (lintegral_mono' ?_ le_rfl) (hw n)
  exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr hn.le)) le_rfl) le_rfl

end Unified.Gaussian
end

-- StableEquation
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace Unified.Stable
open Unified.Clock Unified.Gaussian
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {γ : ℝ}
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {D : MarkedPRM a P F}
theorem WeakSolution.no_large (h : WeakSolution D γ μ X u) (T : ℝ≥0) (L R : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C) :
    ∀ᵐ ω ∂P, Below (fun s => X s ω) T L →
      D.N ω (jumps T R (2 * band C T L) γ u ω) = 0 := by
  obtain ⟨_,I,hi,he⟩ := h.equation _ (test_smooth R)
  obtain ⟨j,hj,hj'⟩ := ucp_subsequence_one
    (f := fun n t ω => primitive a (D.N ω) (markField γ u (test R) ω) n t)
    (g := I) (T := T) (hi T 1 one_pos)
  filter_upwards [hj',he,h.paths.initial,D.finite_on_exhaustion,D.unit_atoms,D.positive_marks]
    with ω hw hew hinit hn ha hz
  intro low
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ha,hz] with p hp hpos
  rintro ⟨ht,hlarge⟩
  apply hlarge.not_ge
  rw [← max_eq_left hpos.le]
  apply jump_bound (a := a) (N := D.N ω) (H := markField γ u (test R) ω)
    (fun n => (hn n).ne) hp (markField_measurable h.paths.predictable γ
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

theorem WeakSolution.clock (h : WeakSolution D γ μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (∫⁻ p, power u (a.val*γ) ω p ∂spaceTime T) < ∞ := by
  obtain ⟨C,hC,hd⟩ := test_second_bound
  have hb (R : ℕ) (y : ℝ) : ‖deriv (deriv (test R)) y‖ ≤ C := by
    refine (hd R y).trans (div_le_self hC ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have ha := zero_lt_one.trans a.property.1
  have hj : 0 ≤ a.val*γ := mul_nonneg ha.le ((one_div_pos.mpr ha).le.trans h.admissible.1)
  have hp (L : ℕ) : 0 < 2 * band C T L := by
    have := cap_pos hC T L
    unfold band
    positivity
  filter_upwards [h.paths.cadlag,
    ae_all_iff.mpr (fun L => D.clock_of_void h.paths.predictable hj T (hp L)),
    ae_all_iff.mpr (fun L => ae_all_iff.mpr (fun R => h.no_large T L R hC (hb R)))]
    with ω hx hv hn
  obtain ⟨L,hl⟩ := below_some_level hx T
  exact hv L (fullJump_null _ _ _ _ _ _ (fun R => hn L R hl))

theorem WeakSolution.global_clock (h : WeakSolution D γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (a.val*γ) ω p ∂spaceTime T) < ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => h.clock n)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  refine lt_of_le_of_lt (lintegral_mono' ?_ le_rfl) (hw n)
  exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr hn.le)) le_rfl) le_rfl
end Unified.Stable
end

-- BridgeSolution
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

open Unified.Gaussian Unified.Clock
variable {D : MarkedPRM a P F} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}
variable [F.IsComplete P] [F.IsRightContinuous]

theorem LocalWeakSolution.toSolution (h : LocalWeakSolution D γ μ X u) : WeakSolution D γ μ X u := by
  refine ⟨h.admissible,h.paths,fun f hf => ?_⟩
  obtain ⟨hm,I,hi,he⟩ := h.equation f hf
  exact ⟨hm,I,hi.isIntegral,he⟩

theorem LocalWeakSolution.global_clock (h : LocalWeakSolution D γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (a.val*γ) ω p ∂spaceTime T) < ∞ :=
  h.toSolution.global_clock
theorem LocalWeakSolution.increments (h : LocalWeakSolution D γ μ X u) (f : ℝ → ℝ) (hf : IsTest f) :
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

end Unified.Stable
end

-- BridgeTesting
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {u : Paths.Field Ω} {γ : ℝ}
    {f : ℝ≥0 × ℝ → ℝ} {B : ℝ}
variable [IsProbabilityMeasure P] {D : MarkedPRM a P F} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} [F.IsComplete P] [F.IsRightContinuous]

theorem LocalWeakSolution.time_test_version (h : LocalWeakSolution D γ μ X u)
    (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ B) :
    ∃ I, Compensated D (timeMarkField γ u f) I ∧ Adapted F I ∧
      Measurable (Function.uncurry I) ∧ ∀ ω, IsCadlag (fun t => I t ω) := by
  apply (D.exists_compensated_iff (timeMarkField_predictable h.paths.predictable γ hf)).mpr
  exact timeMarkField_localCost h.paths.predictable
    ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans h.admissible.1)
    hb h.global_clock
end Unified.Stable
end

-- MildStable
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
open Unified.Mild Unified.Gaussian

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem LocalWeakSolution.operator (h : LocalWeakSolution D γ μ X u) (T : ℝ≥0) :
    ∃ J, Mild.Operator P X T J ∧ ∀ f, Good f →
      ∃ I, Compensated D (timeMarkField γ u f) I ∧ J f =ᵐ[P] I T := by
  classical
  have hex (f : Test) : ∃ I, Good f → Compensated D (timeMarkField γ u f) I := by
    by_cases hf : Good f
    · obtain ⟨hm,B,hb⟩ := hf
      obtain ⟨I,hi,_⟩ := h.time_test_version hm hb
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
      timeMarkField_localCost h.paths.predictable
        ((one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans h.admissible.1)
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
end

-- MildGaussianBase
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    (W : WhiteNoise P F) {H : ℝ≥0 → Ω → ℝ → ℝ}
    {τ : Ω → WithTop ℝ≥0}
open Unified.Clock Unified.Mild
variable {W} {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {f g : Test} (h : WeakSolution W γ μ X u)
namespace WeakSolution

include h in
theorem testLocal (hf : Good f) : LocallySquareIntegrable P (integrand γ u f) := by
  obtain ⟨B,hB⟩ := hf.2
  have hγ : 0 ≤ γ := le_trans (by norm_num) h.admissible.1
  intro t
  filter_upwards [h.clock t] with ω hw
  have hfin := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := B^2)) hw
  rw [spaceTime, lintegral_prod _ (measurable_power h.paths.predictable _ ω).aemeasurable,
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

def baseStop (γ : ℝ) (u : Paths.Field Ω) (k : ℕ) := energyStop (integrand γ u 1) k
theorem goodOne : Good 1 := ⟨measurable_const,1,fun _ => by simp⟩

include h in
theorem stopTime (k : ℕ) : IsStoppingTime F (baseStop γ u k) :=
  (predictable_integrand h.paths.predictable γ goodOne.1).isStoppingTime_energyStop k

include h in
theorem stopCover : ∀ᵐ ω ∂P, Tendsto (fun k => baseStop γ u k ω) atTop (𝓝 ⊤) :=
  ((h.testLocal goodOne).isLocalizingSequence
    (predictable_integrand h.paths.predictable γ goodOne.1)).tendsto_top

omit m in
theorem stopProduct (γ : ℝ) (u : Paths.Field Ω) (f : Test) (k : ℕ) (T : ℝ≥0) (p : ℝ × Ω × ℝ) :
    zeroExtendField (timeWindow 0 T (stopField (baseStop γ u k) (integrand γ u f))) p =
      f (p.1.toNNReal,p.2.2) * zeroExtendField
        (timeWindow 0 T (stopField (baseStop γ u k) (integrand γ u 1))) p := by
  simp only [zeroExtendField,timeWindow,stopField,integrand,Pi.one_apply,one_mul]
  split_ifs <;> simp

include h in
theorem stopMem (hf : Good f) (k : ℕ) :
    MemLp (zeroExtendField (stopField (baseStop γ u k) (integrand γ u f)))
      2 (volume.prod (P.prod volume)) := by
  obtain ⟨B,hB⟩ := hf.2
  have h1 := (predictable_integrand h.paths.predictable γ goodOne.1).memLp_energyStop (P:=P) k
  apply (h1.norm.const_mul B).mono'
    (((predictable_integrand h.paths.predictable γ hf.1).stopField
      (h.stopTime k)).measurable_zeroExtend.aestronglyMeasurable)
  filter_upwards with p
  change ‖zeroExtendField (stopField (baseStop γ u k) (integrand γ u f)) p‖ ≤
    B * ‖zeroExtendField (stopField (baseStop γ u k) (integrand γ u 1)) p‖
  simp only [zeroExtendField,stopField,integrand,Pi.one_apply,one_mul]
  split_ifs <;> simp only [norm_zero,mul_zero,le_refl,norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

def part (hf : Good f) (k : ℕ) (T : ℝ≥0) : Lp ℝ 2 P :=
  integralUpTo W ((predictable_integrand h.paths.predictable γ hf.1).stopField
    (h.stopTime k)) (h.stopMem hf k) T

theorem part_agrees (hf : Good f) (k : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ baseStop γ u k ω →
      localIntegral W (predictable_integrand h.paths.predictable γ hf.1) (h.testLocal hf) T ω =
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
        Tendsto (fun n => (⟨_,(((predictable_integrand h.paths.predictable γ (hf n).1).stopField
          (h.stopTime k)).timeWindow 0 T).mem_closure (hv (hf n))⟩ :
          (elementarySubspace P F).topologicalClosure)) atTop (𝓝 ⟨_,
            (((predictable_integrand h.paths.predictable γ hg.1).stopField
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
    (predictable_integrand h.paths.predictable γ hf.1) (h.testLocal hf) T ω else 0

theorem noise_initial (hf : Good f) : h.noise 0 f = 0 := by
  funext ω
  simp [noise,hf,(localIntegral_spec W (predictable_integrand h.paths.predictable γ hf.1)
    (h.testLocal hf)).2.1]

theorem noise_continuous (hf : Good f) (ω : Ω) : Continuous (fun t => h.noise t f ω) := by
  simp only [noise,dite_eq_left hf]
  exact continuous_const.mul ((localIntegral_spec W _ (h.testLocal hf)).1.1 ω)

theorem noise_adapted (hf : Good f) (t : ℝ≥0) : Measurable[F t] (h.noise t f) := by
  unfold noise
  simp only [dite_eq_left hf]
  exact measurable_const.mul (((localIntegral_spec W (predictable_integrand h.paths.predictable γ hf.1)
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
  refine ⟨predictable_integrand h.paths.predictable γ hf.1,h.testLocal hf,ae_of_all _ fun ω => ?_⟩
  simp only [noise,dite_eq_left hf]

end WeakSolution
end Unified.Gaussian
end

-- ClockOne
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Clock
open Unified.Paths

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Process Ω} {u : Paths.Field Ω}
theorem weak_clock_one_bound {α : ℝ} {μ : FiniteMeasure ℝ} (h : WeakData P F α μ X u) :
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
theorem weak_clock_one {α : ℝ} {μ : FiniteMeasure ℝ} (h : WeakData P F α μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u 1 ω p ∂spaceTime T) < ∞ := by
  filter_upwards [h.cadlag, weak_clock_one_bound h] with ω hx hb
  intro T
  obtain ⟨L, hL⟩ := below_some_level hx T
  exact (hb T L hL).trans_lt (ENNReal.mul_lt_top (by simp) (by simp))

end Unified.Clock
end

-- MildDensity
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild
open Unified.Paths
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Process Ω} {u : Paths.Field Ω} {α : ℝ} {μ : FiniteMeasure ℝ}

theorem weak_current_density (h : WeakData P F α μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T),
      (X s.toNNReal ω : Measure ℝ) = densityMeasure (u s.toNNReal ω) := by
  filter_upwards [h.cadlag, Measure.ae_ae_of_ae_prod h.leftDensity] with ω hy hu
  filter_upwards [ae_restrict_of_ae (current_eq_left hy),
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hu] with s he hs
  exact (congrArg FiniteMeasure.toMeasure he).trans hs

theorem weak_current_pair (h : WeakData P F α μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T), ∀ f : ℝ → ℝ,
      Gaussian.pair (X s.toNNReal ω) f = ∫ x, f x * (u s.toNNReal ω x : ℝ) := by
  filter_upwards [weak_current_density h T] with ω hω
  filter_upwards [hω] with s hs
  intro f
  have hu : Measurable (u s.toNNReal ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := h.predictable
    exact hm.comp ((measurable_const (a := (s.toNNReal,ω))).prodMk measurable_id)
  unfold Gaussian.pair
  rw [hs,densityMeasure,integral_withDensity_eq_integral_smul hu]
  simp only [NNReal.smul_def,smul_eq_mul,mul_comm]

end Unified.Mild
end

-- MildSpaceTime
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild
open Unified.Gaussian
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {X : Paths.Process Ω}
open Unified.HeatStart Unified.MildKernel SheTheorem ProbabilityTheory
open scoped BoundedContinuousFunction
variable {J : Test → Ω → ℝ} {μ : FiniteMeasure ℝ} {Y : Clock.Trajectory}
theorem Operator.weak_duality {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {α : ℝ}
    (op : Operator P X T J) (h : Paths.WeakData P F α μ X u) (G : Source) :
    Good (G.potential T) ∧ ∀ᵐ ω ∂P, IntegrableOn (G.observe u ω) (Ioc (0:ℝ) T) ∧
      (∫ s in Ioc (0:ℝ) T, G.observe u ω s) = pair μ (G.start T) + J (G.potential T) ω := by
  obtain ⟨hg,he⟩ := op.spacetime h.cadlag h.initial G
  refine ⟨hg,?_⟩
  filter_upwards [he,weak_current_pair h T] with ω hw hp
  have hh : G.observe u ω =ᵐ[volume.restrict (Ioc (0:ℝ) T)]
      fun s => pair (X s.toNNReal ω) (G.slice s) := hp.mono fun s hs => (hs (G.slice s)).symm
  exact ⟨hw.1.congr_fun_ae hh.symm, (integral_congr_ae hh).trans hw.2⟩
end Unified.Mild
end

-- MildIdentities
open MeasureTheory Set Filter Topology SheTheorem Unified.Mild Unified.HeatStart Unified.MildKernel
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
namespace Stable.LocalWeakSolution
open Unified.Gaussian
variable {a : Index} {D : MarkedPRM a P F}

theorem duality (h : LocalWeakSolution D γ μ X u) (T : ℝ≥0) (G : Source) :
    ∃ I, Compensated D (timeMarkField γ u (G.potential T)) I ∧
      ∀ᵐ ω ∂P, IntegrableOn (G.observe u ω) (Ioc (0:ℝ) T) ∧
        (∫ s in Ioc (0:ℝ) T, G.observe u ω s) = pair μ (G.start T) +
        I T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator T
  obtain ⟨hg,he⟩ := op.weak_duality h.paths G
  obtain ⟨i,j,hij⟩ := hJ (G.potential T) hg
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw
end Stable.LocalWeakSolution

namespace Gaussian.WeakSolution
variable {W : WhiteNoise P F}

theorem duality (h : WeakSolution W γ μ X u) (T : ℝ≥0) (G : Source) :
    ∃ (hH : PredictableField F (integrand γ u (G.potential T)))
      (hL : LocallySquareIntegrable P (integrand γ u (G.potential T))),
      ∀ᵐ ω ∂P, IntegrableOn (G.observe u ω) (Ioc (0:ℝ) T) ∧
        (∫ s in Ioc (0:ℝ) T, G.observe u ω s) = pair μ (G.start T) +
        Real.sqrt 2 * localIntegral W hH hL T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator T
  obtain ⟨hg,he⟩ := op.weak_duality h.paths G
  obtain ⟨i,j,hij⟩ := hJ (G.potential T) hg
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw
end Gaussian.WeakSolution

end Unified
end

-- ConvObservation
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Conv

variable {Ω : Type*} {T : ℝ≥0} {u : Paths.Field Ω} {ω : Ω}
theorem weak_field_integrable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {α : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    (h : Paths.WeakData P F α μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, Integrable (field T u ω) volume := by
  filter_upwards [Clock.weak_clock_one h] with ω hw
  intro T
  rw [field, integrable_indicator_iff (measurableSet_Ioc.preimage measurable_fst),
    IntegrableOn, ← spaceTime_eq]
  constructor
  · have hm := (Clock.measurable_power h.predictable 1 ω).ennreal_toReal
    simpa [Clock.power] using hm.aestronglyMeasurable (μ := Clock.spaceTime T)
  · rw [hasFiniteIntegral_iff_eNorm]
    simpa [Clock.power] using hw T
end Unified.Conv
end

-- ConvRepresentation
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {a : ℝ} {T : ℝ≥0} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {M : ℝ≥0 → Ω → Space}
theorem weak_represents (h : Paths.WeakData P F a μ X u)
    (he : ∀ G : Mild.Source, ∀ᵐ ω ∂P, (∫ s in Ioc (0:ℝ) T, G.observe u ω s) =
      inner ℝ (test G) (init T μ + M T ω)) :
    ∀ᵐ ω ∂P, Represents T μ u M ω := by
  have hid : ∀ᵐ ω ∂P, field T u ω =ᵐ[volume] (init T μ + M T ω : Space) := by
    refine separate (f := field T u) (k := fun ω => ⇑(init T μ + M T ω : Space))
      ((weak_field_integrable h).mono fun _ hw => (hw T).locallyIntegrable)
      (.of_forall fun _ => (Lp.memLp _).locallyIntegrable (by norm_num)) fun G => ?_
    filter_upwards [weak_field_integrable h, he G] with ω hi hj
    rw [integral_field (hi T), hj, test_pair]
  filter_upwards [hid] with ω hw
  refine ⟨(Lp.memLp _).ae_eq hw.symm, hw, (field_ae hw).trans ?_⟩
  have add : (init T μ + M T ω : Space) =ᵐ[Clock.spaceTime T]
      (⇑(init T μ) + ⇑(M T ω)) := by
    rw [spaceTime_eq]
    exact ae_restrict_of_ae (Lp.coeFn_add _ _)
  filter_upwards [add, init_ae T μ] with p hp hi
  rw [hp, Pi.add_apply, hi]
end Unified.Conv
end

-- ConvIntegrand
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {γ a : ℝ} {T : ℝ≥0} {ω : Ω}
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {W : SheTheorem.WhiteNoise P F}
    {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {ι : Type*} [Countable ι]

theorem weak_gaussian_clock (h : Gaussian.WeakSolution W γ μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock 2 0 T (integrand T γ u) ω ≠ ∞ := by
  filter_upwards [h.global_clock] with ω hw
  exact integrand_clock h.paths.predictable (by norm_num) (hw T).ne

theorem weak_stable_clock (h : Stable.LocalWeakSolution D γ μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock α.val 0 T (integrand T γ u) ω ≠ ∞ := by
  filter_upwards [h.global_clock] with ω hw
  exact integrand_clock h.paths.predictable (zero_lt_one.trans α.property.1) (hw T).ne

theorem weak_gaussian_exists (h : Gaussian.WeakSolution W γ μ X u) (b : HilbertBasis ι ℝ Space) (T : ℝ≥0) :
    ∃ M, Tail.Walsh W b (integrand_pred h.paths.predictable T γ) (weak_gaussian_clock h T) M :=
  Tail.walsh_exists b W _ _

theorem weak_stable_exists (h : Stable.LocalWeakSolution D γ μ X u) (b : HilbertBasis ι ℝ Space) (T : ℝ≥0) :
    ∃ M, Tail.Jump b D (integrand T γ u) 0 T univ M :=
  Tail.jump_exists b D (integrand_pred h.paths.predictable T γ) MeasurableSet.univ (weak_stable_clock h T)

end Unified.Conv
end

-- ConvWhite
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Conv

variable {Ω : Type*} {u : Paths.Field Ω} {γ : ℝ} {T : ℝ≥0}
variable [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {W : WhiteNoise P F}
    {ι : Type*} {b : HilbertBasis ι ℝ Space} {M : ℝ≥0 → Ω → Space}

/-- The Hilbert integral already includes the Gaussian normalization √2. -/
theorem weak_gaussian_pair (h : Gaussian.WeakSolution W γ μ X u)
    (j : Tail.Walsh W b (integrand_pred h.paths.predictable T γ) (weak_gaussian_clock h T) M)
    (G : Mild.Source) :
    ∀ᵐ ω ∂P, (∫ s in Ioc (0:ℝ) T, G.observe u ω s) =
      inner ℝ (test G) (init T μ + M T ω) := by
  have hj := j.scalarize (test G)
  rw [integrand_pair] at hj
  obtain ⟨hp,hl,he⟩ := hj
  obtain ⟨_,_,hd⟩ := h.duality T G
  filter_upwards [he,hd] with ω hw hw'
  rw [inner_add_right,init_pair,hw T]
  exact hw'.2

end Unified.Conv
end

-- ConvJump
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Conv
open Unified.Stable
variable {Ω : Type*} {u : Paths.Field Ω} {γ : ℝ} {T : ℝ≥0}
variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α : Index} {D : MarkedPRM α P F} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {ι : Type*} {b : HilbertBasis ι ℝ Space} {M : ℝ≥0 → Ω → Space}

theorem weak_jump_pair (h : LocalWeakSolution D γ μ X u)
    (j : Tail.Jump b D (integrand T γ u) 0 T univ M) (G : Mild.Source) :
    ∀ᵐ ω ∂P, (∫ s in Ioc (0:ℝ) T, G.observe u ω s) =
      ⟪test G,init T μ + M T ω⟫_ℝ := by
  obtain ⟨I,hi,he⟩ := h.duality T G
  have hj := j.scalarize (integrand_pred h.paths.predictable T γ) MeasurableSet.univ
    (weak_stable_clock h T) (test G)
  rw [jump_field] at hj
  filter_upwards [he,hi.unique hj] with ω hw hω
  rw [hw.2,hω T,inner_add_right,init_pair]
  rfl

end Unified.Conv
end

-- ConvMild
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : SheTheorem.WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem weak_gaussian_mild (h : Gaussian.WeakSolution W γ μ X u) (T : ℝ≥0) :
    ∃ M, Tail.Walsh W basis (integrand_pred h.paths.predictable T γ) (weak_gaussian_clock h T) M ∧
      ∀ᵐ ω ∂P, Represents T μ u M ω := by
  obtain ⟨M,j⟩ := weak_gaussian_exists h basis T
  exact ⟨M,j,weak_represents h.paths (weak_gaussian_pair h j)⟩

theorem weak_stable_mild (h : Stable.LocalWeakSolution D γ μ X u) (T : ℝ≥0) :
    ∃ M, Tail.Jump basis D (integrand T γ u) 0 T univ M ∧
      ∀ᵐ ω ∂P, Represents T μ u M ω := by
  obtain ⟨M,j⟩ := weak_stable_exists h basis T
  exact ⟨M,j,weak_represents h.paths (weak_jump_pair h j)⟩
end Unified.Conv
end

-- Noise
open MeasureTheory Set Filter SheTheorem Unified SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {γ q : ℝ}
  {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem weak_gaussian_mass (h : Gaussian.WeakSolution W γ μ X u) : LMass P (field u) (2*γ) := by
  intro r hr
  filter_upwards [h.global_clock] with ω hw
  have h' := (hw r.toNNReal).ne
  unfold Clock.spaceTime at h'
  rw [Real.coe_toNNReal _ hr.le] at h'
  exact h'

theorem weak_stable_mass (h : Stable.LocalWeakSolution D γ μ X u) : LMass P (field u) (α.val*γ) := by
  intro r hr
  filter_upwards [h.global_clock] with ω hw
  have h' := (hw r.toNNReal).ne
  unfold Clock.spaceTime at h'
  rw [Real.coe_toNNReal _ hr.le] at h'
  exact h'

end SHEClosed.Actual
end

-- Heat
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {γ q a r : ℝ}
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F} {T : ℝ≥0}
theorem weak_gaussian_heat (h : Gaussian.WeakSolution W γ μ X u) (hq : 1 ≤ q) (T : ℝ≥0) :
    ∃ J, Operator P X T J ∧ HeatWindows P F (field u) J 2 γ q T (whiteC q) := by
  obtain ⟨J,op,ho⟩ := h.operator T
  refine ⟨J,op,?_⟩
  intro r hr x
  have hg : 0 < γ := lt_of_lt_of_le (by norm_num) h.admissible.1
  have hc := MildKernel.good_onTime hr x
  obtain ⟨hp,hL,he⟩ := ho _ hc
  have hf := test_finite h.paths.predictable (weak_gaussian_mass h) (by norm_num) hg hc T
  obtain ⟨ι,hι,⟨b⟩⟩ := Tail.basis_exists ℝ
  let := hι.to_subtype
  have hh : Tail.Pred F (probe u γ r x T) := hp
  obtain ⟨M,j⟩ := Tail.walsh_exists b W hh hf
  refine ⟨fun s => M s.toNNReal,?_,?_,?_⟩
  · rw [maximum_eq]
    exact Tail.maximum_meas j.1 (fun ω => (j.2.1 ω).isCadlag) _ _
  · have hs := j.scalarize 1
    rw [probe_window] at hs
    obtain ⟨_,_,hs⟩ := hs
    filter_upwards [he,hs,j.zero] with ω e h' z
    rw [Real.toNNReal_coe,Real.toNNReal_zero,z 0 le_rfl,sub_zero,e]
    simpa only [Real.inner_apply,mul_one,one_mul] using! (h' T).symm
  · rw [maximum_eq,← probe_energy]
    exact white_windows j hq

theorem weak_stable_heat (h : Stable.LocalWeakSolution D γ μ X u) (hq : 1 ≤ q) (hlt : q < α.val)
    (T : ℝ≥0) :
    ∃ J, Operator P X T J ∧ HeatWindows P F (field u) J α.val γ q T (jumpC α q) := by
  obtain ⟨J,op,ho⟩ := h.operator T
  refine ⟨J,op,?_⟩
  intro r hr x
  have ha := zero_lt_one.trans α.property.1
  have hg : 0 < γ := lt_of_lt_of_le (by positivity) h.admissible.1
  have hc := MildKernel.good_onTime hr x
  obtain ⟨I,hi,he⟩ := ho _ hc
  have hf := test_finite h.paths.predictable (weak_stable_mass h) ha hg hc T
  obtain ⟨ι,hι,⟨b⟩⟩ := Tail.basis_exists ℝ
  let := hι.to_subtype
  have hh : Tail.Pred F (probe u γ r x T) := Gaussian.predictable_integrand h.paths.predictable γ hc.1
  obtain ⟨M,j⟩ := Tail.jump_exists b D hh MeasurableSet.univ hf
  refine ⟨fun s => M s.toNNReal,?_,?_,?_⟩
  · rw [maximum_eq]
    exact Tail.maximum_meas j.1 j.2.1 _ _
  · have hs := j.scalarize hh MeasurableSet.univ hf 1
    rw [probe_mark] at hs
    filter_upwards [he,hi.unique hs,j.zero] with ω e h' z
    rw [Real.toNNReal_coe,Real.toNNReal_zero,z 0 le_rfl,sub_zero,e,h' T]
    simp
  · rw [maximum_eq,← probe_energy]
    exact jump_windows j hh MeasurableSet.univ hq hlt
end SHEClosed.Actual
end

-- Strips
open MeasureTheory Set Filter SheTheorem Unified SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology Unified.Conv
noncomputable section
namespace SHEClosed.Actual

variable {Ω : Type*} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ r k x : ℝ} {n : ℕ} {q : ℚ}
    {L : Conv.Space →L[ℝ] Output} {B : Output →L[ℝ] Output}
    {M : ℝ≥0 → Ω → Conv.Space} {N : ℝ≥0 → Ω → Output}
variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {X : Paths.Process Ω} {p : ℝ}

theorem weak_gaussian_strips (h : Gaussian.WeakSolution W γ μ X u) (hp : 1 ≤ p) :
    Strips P u μ 2 γ p (whiteC (2*γ*p)) := by
  intro r hr x
  have hg : 0 < γ := lt_of_lt_of_le (by norm_num) h.admissible.1
  have hj : 1 ≤ 2*γ := by linarith [h.admissible.1]
  obtain ⟨M,j,hm⟩ := Conv.weak_gaussian_mild h r.toNNReal
  refine ⟨remainder M r (scaling 2 γ),hm.mono fun _ hw => rescaled hr _ hw,?_⟩
  intro n
  obtain ⟨L,hL⟩ := reader hr (endCut_lt n) (scaling 2 γ) x
  have ha := arrival_pred h.paths.predictable hr 2 γ x n L
  have hf := ae_of_all P (arrival_finite h.paths.predictable (by norm_num) hg h.admissible.2 hr hL)
  obtain ⟨ι,hι,⟨e⟩⟩ := Tail.basis_exists Output
  let := hι.to_subtype
  obtain ⟨N,l⟩ := Tail.walsh_exists e W ha hf
  refine ⟨fun ω => ⇑(N r.toNNReal ω),Tail.maximum 0 r.toNNReal N,
    ae_of_all _ fun ω => (Lp.stronglyMeasurable _).measurable,
    Tail.maximum_meas l.1 (fun ω => (l.2.1 ω).isCadlag) _ _,
    l.zero.mono (fun _ hz => dominates (hz 0 le_rfl)),?_,
    white_emission l (one_le_mul_of_one_le_of_one_le hj hp)
      (arrival_energy h.paths.predictable (by norm_num) hg h.admissible.2 hr hL)⟩
  intro q _ _
  obtain ⟨B,hB⟩ := output_cut q
  have hs := gate_stop (a:=2) (j:=2*γ) (k:=scaling 2 γ) (x:=x) (n:=n) h.paths.predictable hr
  have hpa : past (r*(q:ℝ)).toNNReal L B (Conv.integrand r.toNNReal γ u) :=
    no_future hr hL hB γ u
  filter_upwards [white_agreement hs hpa j l] with ω hw he
  exact read_before hr hL hB he hw

theorem weak_stable_strips (h : Stable.LocalWeakSolution D γ μ X u) :
    Strips P u μ α.val γ 1 (jumpC α (α.val*γ*1)) := by
  intro r hr x
  have ha0 := zero_lt_one.trans α.property.1
  have hg : 0 < γ := lt_of_lt_of_le (by positivity) h.admissible.1
  have hj : 1 ≤ α.val*γ*1 := by rw [mul_one]; exact (div_le_iff₀' ha0).mp h.admissible.1
  have hj' : α.val*γ*1 < α.val := by simpa using mul_lt_mul_of_pos_left h.admissible.2 ha0
  obtain ⟨M,j,hm⟩ := Conv.weak_stable_mild h r.toNNReal
  refine ⟨remainder M r (scaling α.val γ),hm.mono fun _ hw => rescaled hr _ hw,?_⟩
  intro n
  obtain ⟨L,hL⟩ := reader hr (endCut_lt n) (scaling α.val γ) x
  have ha := arrival_pred h.paths.predictable hr α.val γ x n L
  have hf := ae_of_all P (arrival_finite h.paths.predictable α.property.1 hg h.admissible.2 hr hL)
  obtain ⟨ι,hι,⟨e⟩⟩ := Tail.basis_exists Output
  let := hι.to_subtype
  obtain ⟨N,l⟩ := Tail.jump_exists e D ha MeasurableSet.univ hf
  refine ⟨fun ω => ⇑(N r.toNNReal ω),Tail.maximum 0 r.toNNReal N,
    ae_of_all _ fun ω => (Lp.stronglyMeasurable _).measurable,
    Tail.maximum_meas l.1 l.2.1 _ _,
    l.zero.mono (fun _ hz => dominates (hz 0 le_rfl)),?_,
    jump_emission l ha hj hj' (arrival_energy h.paths.predictable α.property.1 hg h.admissible.2 hr hL)⟩
  intro q _ _
  obtain ⟨B,hB⟩ := output_cut q
  have hpa : past (r*(q:ℝ)).toNNReal L B (Conv.integrand r.toNNReal γ u) :=
    no_future hr hL hB γ u
  filter_upwards [jump_agreement hpa (Conv.integrand_pred h.paths.predictable _ _)
    (Conv.weak_stable_clock h _) ha hf j l] with ω hw he
  exact read_before hr hL hB he hw

end SHEClosed.Actual
end

-- Smoothed
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Weighted

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : FiniteMeasure ℝ} {U : Ω → Slice} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {a γ p q : ℝ} {B K : ℝ≥0∞}
    {T : ℝ≥0} {J : Test → Ω → ℝ}
theorem weak_smoothed_of_windows (path : Paths.WeakData P F a μ X u)
    (op : Operator P X T J) (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hp : 1 ≤ p) (hq : 0 < q) (hqa : q ≤ a*p) (hk : K ≠ ⊤) (hb : B ≠ ⊤)
    (hi : LMass P (field u) (a*γ)) (mild : ScaledMild P (field u) μ a γ p K)
    (windows : HeatWindows P F (field u) J a γ q T B) :
    SmoothedBound P μ J T (scaling a γ) γ q (rootC a p q B (boundC a (a*γ) p K)).toReal := by
  intro r hr x
  have hr0 := T.val_nonneg.trans_lt hr
  have ha0 := zero_lt_one.trans ha
  have hg0 : 0 < γ := lt_of_lt_of_le (by positivity) hg
  have hu := field_measurable F path.predictable
  have hm : Measurable (fun ω => scaleClock a γ r x (field u ω)) :=
    (measurable_cost _ _ _ (scaled_measurable r (scaling a γ) hu)).lintegral_prod_right'
      (ν:=unitBox.restrict univ)
  have hA := scaled_moment ha ha' hg hg' hp hk hu hi mild hr0 x
  have hp0 := zero_lt_one.trans_le hp
  have hf := ae_lt_top (hm.pow_const p) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (boundC_finite _ _ _ _) (ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top⟩)) hA)
  obtain ⟨M,hmax,hend,hwin⟩ := windows r hr x
  have henergy := heat_energy ha hg0 hg' hr x hu
  have hfinite : ∀ᵐ ω ∂P, energy a 0 T (heatInput (field u) γ r x) ω < ⊤ := by
    filter_upwards [hf] with ω h
    exact lt_of_le_of_lt (henergy ω) (ENNReal.mul_lt_top
      (ENNReal.rpow_ne_top_of_nonneg ha0.le ENNReal.ofReal_ne_top).lt_top
      ((ENNReal.rpow_lt_top_iff_of_pos hp0).mp h))
  have hw := (noise_clock_window P (F 0) (F.le _) le_rfl T.val_nonneg _ _ hfinite hmax
    (measurable_heat_energy _ _ _ _ _ hu) hwin).2.1
  apply norm_from_clock ha hp hq hqa (div_nonneg (HeatStart.nonneg _ _ _) (by positivity)) hg0
    (by positivity) hb (boundC_finite _ _ _ _) hm hA
  · have hpos := sub_pos.mpr hr
    let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun y => heatKernel (r-T) (x-y),(continuous_heatKernel hpos).comp
        (continuous_const.sub continuous_id)⟩ (heatKernel (r-T) 0) (by
          intro y z
          rw [Real.dist_eq,abs_le]
          dsimp
          constructor <;> linarith [heatKernel_nonneg (r-T) (x-y),
            heatKernel_nonneg (r-T) (x-z),heatKernel_le_at_zero hpos (x-y),heatKernel_le_at_zero hpos (x-z)])
    apply (((pairing_measurable g).comp (path.adapted.measurable (i:=T))).sub
      (measurable_const (a:=HeatStart.evolve μ r x))).aestronglyMeasurable.congr
    filter_upwards [op.smoothed path.cadlag path.initial hr x] with ω h
    exact sub_eq_iff_eq_add'.mpr h
  · apply le_trans _ (hw.trans (mul_le_mul_right (lintegral_mono fun ω =>
      ENNReal.rpow_le_rpow (henergy ω) (by positivity : 0 ≤ q/a)) B))
    apply lintegral_mono_ae
    filter_upwards [hend] with ω h
    rw [h]
    exact ENNReal.rpow_le_rpow (le_iSup₂_of_le (T:ℝ) (show (T:ℝ) ∈ Icc 0 (T:ℝ) from
      ⟨T.val_nonneg,le_rfl⟩) le_rfl) hq.le

end SHEClosed.Weighted
end

-- Compose
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Weighted

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : FiniteMeasure ℝ} {U : Ω → Slice} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {a γ p q : ℝ} {B K : ℝ≥0∞}
    {T : ℝ≥0} {J : Test → Ω → ℝ}
theorem weak_smoothed_of_strips (path : Paths.WeakData P F a μ X u)
    (op : Operator P X T J) (ha : 1 < a) (ha' : a ≤ 2) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hp : 1 ≤ p) (hq : 0 < q) (hqa : q ≤ a*p) (hk : K ≠ ⊤) (hb : B ≠ ⊤)
    (hi : LMass P (field u) (a*γ)) (strips : Strips P u μ a γ p K)
    (windows : HeatWindows P F (field u) J a γ q T B) :
    SmoothedBound P μ J T (scaling a γ) γ q (coefficient a γ p q B K) := by
  apply weak_smoothed_of_windows path op ha ha' hg hg' hp hq hqa hk hb hi _ windows
  intro r hr x
  have ha0 := zero_lt_one.trans ha
  have hg0 : 0 < γ := lt_of_lt_of_le (by positivity) hg
  exact local_of_strips (by positivity)
    (scaled_measurable _ _ (field_measurable F path.predictable)) (strips r hr x)
end SHEClosed.Weighted
end
