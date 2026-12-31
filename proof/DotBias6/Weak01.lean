import DotBias6.Weak00

/- Unified/LipMildBase.lean at 710c9d1, SHA256 be893f6bbabe398788ef91bfb8e903bf08828d6e773475e6577d791e5567cece -/
section
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Gaussian Stable Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {b : ℝ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}


omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem path_random_l28 {α : ℝ} (h : Paths.WeakData P F α μ X u) :
    RandomPaths P F α (fun _ => μ) X u :=
  ⟨h.adapted,h.initial,h.cadlag,h.gaussian,h.predictable,h.leftDensity⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem L28Jump.amp_equation (h : L28Jump D b μ X u)
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (f : ℝ → ℝ) (hf : IsTest f) :
    ∃ I, Compensated D (fun z => markField 1 (amp b u) f z.1 z.2) I ∧
      Dynamics P (fun _ => μ) X f I := by
  have he : (fun z : Ω × Point => markField 1 (amp b u) f z.1 z.2) = markTest b u f := by
    funext z
    simp only [markField,amp,markTest,testField,Real.rpow_one,Real.coe_toNNReal _ (hn _ _)]
  rw [he]
  exact h.equation f hf

end Unified.Couple
end
end

/- Unified/LipMildClock.lean at 710c9d1, SHA256 21ed57d6fe715e0df03c99936f02a77e1a8ab62a8aa636e1dbba329e415c2d88 -/
section
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Gaussian Stable Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {b : ℝ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}

open Unified.Clock
variable {C : ℝ}
omit [F.IsRightContinuous] in
theorem L28Jump.no_large (h : L28Jump D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) (L R : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C) :
    ∀ᵐ ω ∂P, Below (fun s => X s ω) T L →
      D.N ω (jumps T R (2 * band C T L) 1 (amp b u) ω) = 0 := by
  obtain ⟨I,hi,he⟩ := h.amp_equation hn _ (test_smooth R)
  obtain ⟨j,hj,hj'⟩ := ucp_subsequence_one
    (f := fun n t ω => primitive a (D.N ω) (markField 1 (amp b u) (test R) ω) n t)
    (g := I) (T := T) (hi.isIntegral T 1 one_pos)
  filter_upwards [hj',he,h.paths.initial,D.finite_on_exhaustion,D.unit_atoms,D.positive_marks]
    with ω hw hew hinit hn ha hz
  intro low
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ha,hz] with p hp hpos
  rintro ⟨ht,hlarge⟩
  apply hlarge.not_ge
  rw [← max_eq_left hpos.le]
  apply jump_bound (a := a) (N := D.N ω) (H := markField 1 (amp b u) (test R) ω)
    (fun n => (hn n).ne) hp (markField_measurable (amp_pred hb h.paths.predictable) 1
      (test_smooth R).1.continuous.measurable ω) _ ht.1 ht.2
  · intro hf
    obtain ⟨k,hk,hk'⟩ := (hw.and (hj.tendsto_atTop.eventually hf)).exists
    apply hk'
    intro t ht'
    have h2 : 0 < Real.sqrt 2 := by positivity
    have hv := noise_lt_cap (v := I t ω / Real.sqrt 2) (ω := ω) hC hd ht' low (by
      rw [hinit,mul_div_cancel₀ _ h2.ne']
      exact (hew.2 t).2.2.2)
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
theorem L28Jump.clock (h : L28Jump D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (∫⁻ p, power (amp b u) (a.val*1) ω p ∂spaceTime T) < ∞ := by
  obtain ⟨C,hC,hd⟩ := test_second_bound
  have hbound (R : ℕ) (y : ℝ) : ‖deriv (deriv (test R)) y‖ ≤ C := by
    refine (hd R y).trans (div_le_self hC ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have ha := zero_lt_one.trans a.property.1
  have hj : 0 ≤ a.val*1 := mul_nonneg ha.le zero_le_one
  have hp (L : ℕ) : 0 < 2 * band C T L := by
    have := cap_pos hC T L
    unfold band
    positivity
  filter_upwards [h.paths.cadlag,
    ae_all_iff.mpr (fun L => D.clock_of_void (amp_pred hb h.paths.predictable) hj T (hp L)),
    ae_all_iff.mpr (fun L => ae_all_iff.mpr (fun R => h.no_large hb hn T L R hC (hbound R)))]
    with ω hx hv hn
  obtain ⟨L,hl⟩ := below_some_level hx T
  exact hv L (fullJump_null _ _ _ _ _ _ (fun R => hn L R hl))

omit [F.IsRightContinuous] in
theorem L28Jump.global_clock (h : L28Jump D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power (amp b u) (a.val*1) ω p ∂spaceTime T) < ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => h.clock hb hn n)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  refine lt_of_le_of_lt (lintegral_mono' ?_ le_rfl) (hw n)
  exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr hn.le)) le_rfl) le_rfl
end Unified.Couple
end
end

/- Unified/LipMildOperator.lean at 710c9d1, SHA256 a5ae491ae2f5deb257c86c0ef0fcccf5e4facb0a0591ba65a290f0e680abc643 -/
section
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Gaussian Stable Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {b : ℝ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}

open Unified.Mild

theorem L28Jump.operator (h : L28Jump D b μ X u)
    (hbm : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r)
    (T : ℝ≥0) :
    ∃ J, Mild.Operator P X T J ∧ ∀ f, Good f →
      ∃ I, Compensated D (timeMarkField 1 (amp b u) f) I ∧ J f =ᵐ[P] I T := by
  have hc := h.global_clock hbm hn
  have hpredict := amp_pred hbm h.paths.predictable
  classical
  have hγ : (0:ℝ) ≤ 1 := zero_le_one
  have hex (f : Test) : ∃ I, Good f → Compensated D (timeMarkField 1 (amp b u) f) I := by
    by_cases hf : Good f
    · obtain ⟨hm,B,hb⟩ := hf
      obtain ⟨I,hi,_⟩ := (D.exists_compensated_iff
        (timeMarkField_predictable hpredict 1 hm)).mpr
          (timeMarkField_localCost hpredict hγ hb hc)
      exact ⟨I,fun _ ↦ hi⟩
    · exact ⟨0, fun hx ↦ (hf hx).elim⟩
  choose I hi using hex
  have hadd {f g : Test} (hf : Good f) (hg : Good g) :
      I (f + g) T =ᵐ[P] I f T + I g T := by
    have ha := (hi f hf).add (hi g hg)
    have he : timeMarkField 1 (amp b u) f + timeMarkField 1 (amp b u) g = timeMarkField 1 (amp b u) (f+g) := by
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
    have hcost : LocalCost a P (timeMarkField 1 (amp b u) (fun _ ↦ B)) :=
      timeMarkField_localCost hpredict hγ (fun _ ↦ le_rfl) hc
    refine Compensated.dominated (fun n ↦ hi (f n) ⟨hm n,B,hb n⟩) (hi g hg) hcost ?_ ?_ T
    · intro n z
      simp only [timeMarkField,abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((hb n _).trans (le_abs_self _)) (abs_nonneg _)) (abs_nonneg _)
    · intro z
      exact ((hl (z.2.1,z.2.2.1)).mul tendsto_const_nhds).mul tendsto_const_nhds
  · intro s t hst ht f hf
    obtain ⟨L,hL,he⟩ := h.amp_equation hn f hf
    filter_upwards [he,(hi _ (good_block s t hf)).unique (hL.block hst)] with ω hw heq
    have ha := heq T
    rw [min_eq_left ht,min_eq_left (hst.trans ht)] at ha
    rw [ha]
    obtain ⟨_, _, hs, es⟩ := hw.2 s
    obtain ⟨_, _, ht', et⟩ := hw.2 t
    have hsub := ht'.mono_set (Ioc_subset_Ioc_left s.coe_nonneg)
    refine ⟨hsub, ?_⟩
    have hu := setIntegral_union (s := Ioc (0 : ℝ) s) (t := Ioc (s : ℝ) t)
      (disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1))
      measurableSet_Ioc hs hsub
    rw [Ioc_union_Ioc_eq_Ioc s.coe_nonneg (NNReal.coe_le_coe.mpr hst)] at hu
    rw [et,es,hu]
    ring

end Unified.Couple
end
end

/- Unified/LipMildDual.lean at 710c9d1, SHA256 5e74447e10fbeeb94779b7f96b9172dba48988e3a62e3d277fef72f13337b87f -/
section
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Gaussian Stable Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {b : ℝ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}

open Unified.Mild Unified.HeatStart Unified.MildKernel
open scoped BoundedContinuousFunction

namespace L28Jump
open Unified.Gaussian


theorem duality (h : L28Jump D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) (G : Source) :
    ∃ I, Compensated D (timeMarkField 1 (amp b u) (G.potential T)) I ∧
      ∀ᵐ ω ∂P, IntegrableOn (G.observe u ω) (Ioc (0:ℝ) T) ∧
        (∫ s in Ioc (0:ℝ) T, G.observe u ω s) = pair μ (G.start T) +
        I T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator hb hn T
  obtain ⟨hg,he⟩ := random_duality op (path_random_l28 h.paths) G
  obtain ⟨i,j,hij⟩ := hJ (G.potential T) hg
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem terminal (h : L28Jump D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∃ I, Compensated D (timeMarkField 1 (amp b u) (backward T T f)) I ∧
      ∀ᵐ ω ∂P, pair (X T ω) f = pair μ (heat f T) +
        I T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator hb hn T
  have he := random_terminal op (path_random_l28 h.paths) f hf
  obtain ⟨i,j,hij⟩ := hJ (backward T T f) (backward_good T T f)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

theorem smoothed (h : L28Jump D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) {r : ℝ} (hr : (T:ℝ) < r) (y : ℝ) :
    ∃ I, Compensated D (timeMarkField 1 (amp b u) (onTime T (MildKernel.φ r y))) I ∧
      ∀ᵐ ω ∂P, evolve (X T ω) (r - T) y = evolve μ r y +
        I T ω := by
  obtain ⟨J,op,hJ⟩ := h.operator hb hn T
  have he := random_smoothed op (path_random_l28 h.paths) hr y
  obtain ⟨i,j,hij⟩ := hJ (onTime T (MildKernel.φ r y)) (good_onTime hr y)
  refine ⟨i,j,?_⟩
  filter_upwards [he,hij] with ω hw hj
  rw [← hj]
  exact hw

end L28Jump

namespace WhiteEquation


end WhiteEquation

end Unified.Couple
end
end

/- Unified/LipMild.lean at 710c9d1, SHA256 bb3167578fcb9d36da8861c1d67b75276e62851a5b5d21ae0ff23fb2f13c8dad -/
section
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Stable Shift Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {b : ℝ → ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {a : Index} {D : MarkedPRM a P F}

omit [F.IsRightContinuous] in
theorem L28Jump.conv_clock (h : L28Jump D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Tail.clock a.val 0 T (integrand T 1 (amp b u)) ω ≠ ∞ := by
  filter_upwards [h.global_clock hb hn] with ω hw
  exact integrand_clock (amp_pred hb h.paths.predictable) (zero_lt_one.trans a.property.1) (hw T).ne

theorem L28Jump.mild (h : L28Jump D b μ X u)
    (hb : Measurable (Function.uncurry b))
    (hn : ∀ (y : ℝ) (r : ℝ≥0), 0 ≤ b y r) (T : ℝ≥0) :
    ∃ M, Tail.Jump basis D (integrand T 1 (amp b u)) 0 T univ M ∧
      ∀ᵐ ω ∂P, Represents T μ u M ω := by
  obtain ⟨M,j⟩ := Tail.jump_exists basis D (integrand_pred (amp_pred hb h.paths.predictable) T 1)
    MeasurableSet.univ (h.conv_clock hb hn T)
  refine ⟨M,j,random_represents (path_random_l28 h.paths) fun G => ?_⟩
  obtain ⟨I,hi,he⟩ := h.duality hb hn T G
  have hj := j.scalarize (integrand_pred (amp_pred hb h.paths.predictable) T 1) MeasurableSet.univ
    (h.conv_clock hb hn T) (test G)
  rw [jump_field] at hj
  filter_upwards [he,hi.unique hj] with ω hw hω
  rw [hw.2,hω T,inner_add_right,init_pair]
  rfl

end Unified.Couple
end
end

/- Unified/Local16/Order.lean at 710c9d1, SHA256 d018c8ac6fa47a0f9f2247567f3467fafd3ad0c24238617e92e901c4c13b4fcd -/
section
open MeasureTheory Set Filter Topology Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Paths.Process Ω}
  {u v : Paths.Field Ω} {μ ν : FiniteMeasure ℝ}

omit [IsProbabilityMeasure P] in
theorem current_order_l28 (hx : Paths.WeakData P F a.val μ X u)
    (hy : Paths.WeakData P F a.val ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ y ∂volume,
      v s.toNNReal ω y ≤ u s.toNNReal ω y := by
  filter_upwards [hx.cadlag,hy.cadlag,Measure.ae_ae_of_ae_prod hx.leftDensity,
    Measure.ae_ae_of_ae_prod hy.leftDensity,ho] with ω hX hY hu hv hw
  filter_upwards [hu,hv,ae_restrict_of_ae (Mild.current_eq_left hX),
    ae_restrict_of_ae (Mild.current_eq_left hY)] with s hs hs' h₁ h₂
  have h : Paths.densityMeasure (v s.toNNReal ω) ≤ Paths.densityMeasure (u s.toNNReal ω) := by
    rw [← hs, ← hs', ← h₁, ← h₂]
    exact hw _
  have hm : Measurable (fun y => (v s.toNNReal ω y : ℝ≥0∞)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hv' : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) := hy.predictable
    exact (hv'.comp (measurable_prodMk_left (x := (s.toNNReal,ω)))).coe_nnreal_ennreal
  have hle : (fun y => (v s.toNNReal ω y : ℝ≥0∞)) ≤ᵐ[volume]
      (fun y => (u s.toNNReal ω y : ℝ≥0∞)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm fun B hB _ => ?_
    simpa only [Paths.densityMeasure,withDensity_apply _ hB] using (h B)
  exact hle.mono fun _ h' => ENNReal.coe_le_coe.mp h'

theorem atom_order_l28 (D : MarkedPRM a P F) (hx : Paths.WeakData P F a.val μ X u)
    (hy : Paths.WeakData P F a.val ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    ∀ᵐ ω ∂P, ∀ p, D.N ω {p} ≠ 0 → observed v (ω,p) ≤ observed u (ω,p) := by
  have hu := observed_pred hx.predictable
  have hv := observed_pred hy.predictable
  let E := {z | observed u z < observed v z}
  have hp : MarkedPredictable F (E.indicator (fun _ => (1:ℝ))) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hm := measurableSet_lt (show Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ =>
      observed u (p.1.2,p.1.1,p.2)) from hu) hv
    unfold MarkedPredictable
    convert (measurable_const (a := (1:ℝ))).indicator hm using 1
    funext p
    simp only [E, Set.indicator, mem_ofPred_eq]
  have hm := measurableSet_le hv.measurable hu.measurable
  have he : ∀ᵐ z ∂P.prod (intensity a), observed v z ≤ observed u z := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [current_order_l28 hx hy ho] with ω hw
    apply (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hm)).mpr
    filter_upwards [nnreal_time (R := fun s => ∀ᵐ y ∂volume, v s ω y ≤ u s ω y) hw] with s hs
    exact Measure.quasiMeasurePreserving_fst.ae (hs.mono fun _ h => NNReal.coe_le_coe.mpr h)
  have hz := measure_eq_zero_iff_ae_notMem.mpr
    (show ∀ᵐ z ∂P.prod (intensity a), z ∉ E from he.mono fun _ h => h.not_gt)
  exact (null_at_atoms D hp hz).mono fun _ h p hp' => le_of_not_gt (h p hp')

end Unified.Local16
end
end
