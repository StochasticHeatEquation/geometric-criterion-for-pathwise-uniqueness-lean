import SHEUnified.R2.ImpulseReadExcess
import SHEUnified.R2.InsertOutput
import SHEUnified.R2.FreeTestComposition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- Pathwise smoothing on the original stopping-time list. The predictable
   integrand only sees the strict past. The deterministic-time read puts
   back exactly the batch at its endpoint. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace OrderChain.Impulse
open Unified Unified.Theory10 SHEUnified.R2

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {T : ℝ≥0} {n l : ℕ} {I : Inserts F n} {J : Inserts F l}

abbrev Time := WithTop ℝ≥0
abbrev Read := Time → FiniteMeasure ℝ →+ ℝ
def width (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
def frac (k : ℕ) (t r : ℝ) := min 1 (max 0 (t-r) / width k)
def rate (k : ℕ) (t r : ℝ) := if t ∈ Ioc r (r+width k) then 1 / width k else 0

lemma width_pos (k : ℕ) : 0 < width k := by unfold width; positivity
lemma rate_pos (k : ℕ) (t r : ℝ) : 0 ≤ rate k t r := by
  unfold rate
  split
  · exact one_div_nonneg.mpr (width_pos k).le
  exact le_rfl

lemma frac_range (k : ℕ) (t r : ℝ) : frac k t r ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (div_nonneg (le_max_left _ _) (width_pos k).le),min_le_left _ _⟩

lemma frac_one {r t : ℝ} (hr : r < t) : ∀ᶠ k in atTop, frac k t r = 1 := by
  have ht : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hr))] with k hk
  apply min_eq_left
  rw [le_div_iff₀ (width_pos k),one_mul]
  exact hk.le.trans (le_max_right _ _)

/-- The contribution after applying the semigroup at the end of a
    pulse. No claim about a trace at zero lag is needed. -/
theorem pulse_formula (k : ℕ) (r t : ℝ) {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ s, r < s → s < t → f s = c) :
    (∫ s in Ioc r (min t (r+width k)), (1 / width k) * f s) = frac k t r * c := by
  have hw := width_pos k
  have he : (fun s => (1/width k) * f s) =ᵐ[volume.restrict (Ioc r (min t (r+width k)))]
      fun _ => (1/width k) * c := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [h s hs.1 (lt_of_lt_of_le hs.2 (min_le_left _ _))]
  rw [integral_congr_ae he,setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,frac]
  rcases le_or_gt t r with ht|ht
  · rw [min_eq_left (by linarith : t ≤ r+width k),
      max_eq_right (sub_nonpos.mpr ht),max_eq_left (sub_nonpos.mpr ht),zero_div,
      min_eq_right zero_le_one,zero_mul,zero_mul]
  rw [max_eq_right (sub_nonneg.mpr ht.le)]
  rcases le_or_gt t (r+width k) with he'|he'
  · rw [min_eq_left he',max_eq_left (sub_nonneg.mpr ht.le),
      min_eq_right ((div_le_iff₀ hw).mpr (by linarith))]
    ring
  rw [min_eq_right he'.le,add_sub_cancel_left,max_eq_left hw.le,
    min_eq_left ((le_div_iff₀ hw).mpr (by linarith))]
  field_simp

theorem free_pulse (k : ℕ) (μ : FiniteMeasure ℝ) (r t x : ℝ) :
    (∫ s in Ioc r (min t (r+width k)), (1 / width k) *
      (∫ y, heatKernel (t-s) (x-y) * HeatStart.evolve μ (s-r) y)) =
        frac k t r * HeatStart.evolve μ (t-r) x := by
  apply pulse_formula
  intro s h₁ h₂
  rw [HeatStart.semigroup μ (sub_pos.mpr h₂) (sub_pos.mpr h₁),show t-s+(s-r)=t-r by ring]

def weighted (I : Inserts F n) (ω : Ω) (w : Time → ℝ) (A : Read) :=
  ∑ i, w (I.time i ω) * A (I.time i ω) (I.mass i ω)

def scale (w : Time → ℝ) (A : Read) (r : Time) : FiniteMeasure ℝ →+ ℝ where
  toFun μ := w r * A r μ
  map_zero' := by simp
  map_add' μ ν := by rw [map_add,mul_add]

/-- Both domains may use different kernels. There is no matching of
    individual atoms, and no assumption relating the list lengths. -/
theorem weighted_order (ho : OrderedImpulses P T I J) :
    ∀ᵐ ω ∂P, ∀ (w : Time → ℝ) (A B : Read),
      (∀ r, 0 ≤ w r) →
      (∀ r, (T : Time) < r → ∀ μ, A r μ = 0 ∧ B r μ = 0) →
      (∀ r, r ≤ (T : Time) → ∀ μ ν : FiniteMeasure ℝ,
        μ.toMeasure ≤ ν.toMeasure → A r μ ≤ B r ν) →
      weighted I ω w A ≤ weighted J ω w B := by
  classical
  filter_upwards [(ordered_impulses_iff T I J).mp ho] with ω hw w A B hn hz hm
  let s := Finset.univ.image (fun i => I.time i ω) ∪ Finset.univ.image (fun i => J.time i ω)
  have hi (i) : I.time i ω ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hj (i) : J.time i ω ∈ s := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  change (∑ i, scale w A (I.time i ω) (I.mass i ω)) ≤
    ∑ i, scale w B (J.time i ω) (J.mass i ω)
  rw [group_impulse_read I ω (scale w A) s hi,group_impulse_read J ω (scale w B) s hj]
  apply Finset.sum_le_sum
  intro r _
  change w r * A r (impulseAt I ω r) ≤ w r * B r (impulseAt J ω r)
  apply mul_le_mul_of_nonneg_left _ (hn r)
  rcases le_or_gt r (T : Time) with hr|hr
  · exact hm r hr _ _ (hw r hr)
  exact le_of_eq ((hz r hr _).1.trans (hz r hr _).2.symm)

abbrev Plane := ℝ × ℝ
def pulse (k : ℕ) (I : Inserts F n) (ω : Ω) (p : Plane) : ℝ :=
  weighted I ω (fun r => rate k p.1 r.untopA) (earlierFlow p)
def spread (k : ℕ) (I : Inserts F n) (ω : Ω) (p : Plane) : ℝ :=
  weighted I ω (fun r => frac k p.1 r.untopA) (earlierFlow p)

lemma earlier_eval (p : Plane) (r : Time) (μ : FiniteMeasure ℝ) :
    earlierFlow p r μ = if r < (p.1.toNNReal : Time) then impulseFlow r μ p else 0 := rfl

lemma earlier_nonneg (p : Plane) (r : Time) (μ : FiniteMeasure ℝ) :
    0 ≤ earlierFlow p r μ := by
  rw [earlier_eval]
  split
  · exact HeatStart.nonneg _ _ _
  exact le_rfl

lemma earlier_mono (p : Plane) (r : Time) (μ ν : FiniteMeasure ℝ)
    (h : μ.toMeasure ≤ ν.toMeasure) : earlierFlow p r μ ≤ earlierFlow p r ν := by
  rw [earlier_eval,earlier_eval]
  split
  · by_cases ht : 0 < p.1 - r.untopA
    · exact HeatStart.mono μ h ht _
    simp [impulseFlow,HeatStart.evolve,heatKernel,ht]
  exact le_rfl

theorem free_order (ho : OrderedImpulses P T I J) :
    ∀ᵐ ω ∂P, ∀ (k : ℕ) (p : Plane), p.1.toNNReal ≤ T →
      (0 ≤ pulse k I ω p ∧ pulse k I ω p ≤ pulse k J ω p) ∧
      spread k I ω p ≤ spread k J ω p := by
  filter_upwards [weighted_order ho] with ω hw k p hp
  have hz : ∀ r, (T : Time) < r → ∀ μ, earlierFlow p r μ = 0 ∧ earlierFlow p r μ = 0 := by
    intro r hr μ
    have h : ¬ r < (p.1.toNNReal : Time) := (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hp) hr).not_gt
    exact ⟨(earlier_eval _ _ _).trans (ite_eq_right h),(earlier_eval _ _ _).trans (ite_eq_right h)⟩
  refine ⟨⟨?_,hw _ _ _ (fun _ => rate_pos _ _ _) hz (fun r _ => earlier_mono p r)⟩,
    hw _ _ _ (fun _ => (frac_range _ _ _).1) hz (fun r _ => earlier_mono p r)⟩
  unfold pulse weighted
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (rate_pos _ _ _) (earlier_nonneg _ _ _)

lemma lag_pos {r : Time} {t : ℝ} (h : r < (t.toNNReal : Time)) : (r.untopA : ℝ) < t := by
  have hc : (r.untopA : Time) = r := by
    rw [WithTop.untopA_eq_untop (ne_top_of_lt h),WithTop.coe_untop]
  have ha : r.untopA < t.toNNReal := WithTop.coe_lt_coe.mp (hc.trans_lt h)
  have ht := Real.toNNReal_pos.mp (lt_of_le_of_lt (show (0:ℝ≥0) ≤ r.untopA from bot_le) ha)
  simpa only [Real.coe_toNNReal t ht.le] using NNReal.coe_lt_coe.mpr ha

lemma earlier_meas (r : Time) (μ : FiniteMeasure ℝ) :
    Measurable (fun p : Plane => earlierFlow p r μ) := by
  by_cases hr : r = ⊤
  · simp only [hr,earlier_eval,not_top_lt,ite_false]
    exact measurable_const
  have hc : (r.untopA : Time) = r := by
    rw [WithTop.untopA_eq_untop hr,WithTop.coe_untop]
  have ht : MeasurableSet {p : Plane | r < (p.1.toNNReal : Time)} := by
    have e : {p : Plane | r < (p.1.toNNReal : Time)} =
        {p : Plane | r.untopA < p.1.toNNReal} := by
      ext p
      change r < (p.1.toNNReal : Time) ↔ r.untopA < p.1.toNNReal
      exact (show r < (p.1.toNNReal : Time) ↔ (r.untopA : Time) < (p.1.toNNReal : Time)
        by rw [hc]).trans WithTop.coe_lt_coe
    rw [e]
    exact measurableSet_lt measurable_const measurable_fst.real_toNNReal
  simp only [earlier_eval]
  refine Measurable.ite ht ?_ measurable_const
  have hm : Measurable (fun q : Plane × ℝ =>
      heatKernel (q.1.1 - r.untopA) (q.1.2 - q.2)) := by
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const (measurable_fst.fst.sub measurable_const))
    · fun_prop
    exact measurable_const
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ.toMeasure)).measurable

lemma spread_meas (k : ℕ) (I : Inserts F n) (ω : Ω) : Measurable (spread k I ω) := by
  unfold spread weighted
  apply Finset.measurable_fun_sum
  intro i _
  refine Measurable.mul ?_ (earlier_meas _ _)
  change Measurable (fun p : Plane => frac k p.1 (I.time i ω).untopA)
  unfold frac
  fun_prop

lemma raw_eq (I : Inserts F n) (ω : Ω) (p : Plane) :
    beforeInput I 0 impulseFlow ω p = ∑ i, earlierFlow p (I.time i ω) (I.mass i ω) := by
  simp only [beforeInput,Pi.zero_apply,zero_add,earlier_eval]

lemma spread_bound (k : ℕ) (I : Inserts F n) (ω : Ω) (p : Plane) :
    spread k I ω p ∈ Icc 0 (beforeInput I 0 impulseFlow ω p) := by
  rw [raw_eq]
  unfold spread weighted
  exact ⟨Finset.sum_nonneg fun _ _ =>
    mul_nonneg (frac_range _ _ _).1 (earlier_nonneg _ _ _),
    Finset.sum_le_sum fun _ _ =>
      mul_le_of_le_one_left (earlier_nonneg _ _ _) (frac_range _ _ _).2⟩

lemma spread_exact (I : Inserts F n) (ω : Ω) (p : Plane) :
    ∀ᶠ k in atTop, spread k I ω p = beforeInput I 0 impulseFlow ω p := by
  have hi : ∀ᶠ k in atTop, ∀ i,
      frac k p.1 (I.time i ω).untopA * earlierFlow p (I.time i ω) (I.mass i ω) =
        earlierFlow p (I.time i ω) (I.mass i ω) := by
    apply eventually_all.mpr
    intro i
    by_cases h : I.time i ω < (p.1.toNNReal : Time)
    · filter_upwards [frac_one (lag_pos h)] with k hk
      rw [hk,one_mul]
    exact Eventually.of_forall fun _ => by rw [earlier_eval,ite_eq_right h,mul_zero]
  filter_upwards [hi] with k hk
  rw [raw_eq]
  unfold spread weighted
  exact Finset.sum_congr rfl fun i _ => hk i

lemma raw_mem (T : ℝ≥0) (I : Inserts F n) (ω : Ω) :
    MemLp (beforeInput I 0 impulseFlow ω) 2 (Clock.spaceTime T) := by
  have h : Clock.spaceTime T ≤ (volume : Measure Plane) := by
    rw [open_clock_strip]
    exact Measure.restrict_le_self
  exact ((Lp.memLp (insertOutput T I ω)).mono_measure h).ae_eq (insert_output_ae T I ω)

theorem pulse_square (T : ℝ≥0) (k : ℕ) (I : Inserts F n) (ω : Ω) :
    MemLp (pulse k I ω) 2 (Clock.spaceTime T) := by
  have hm : Measurable (pulse k I ω) := by
    unfold pulse weighted
    apply Finset.measurable_fun_sum
    intro i _
    refine Measurable.mul ?_ (earlier_meas _ _)
    exact Measurable.ite (measurable_fst measurableSet_Ioc) measurable_const measurable_const
  refine (raw_mem T I ω).of_le_mul (c := 1 / width k) hm.aestronglyMeasurable ?_
  filter_upwards with p
  have hp : 0 ≤ pulse k I ω p := by
    unfold pulse weighted
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (rate_pos _ _ _) (earlier_nonneg _ _ _)
  have hn : 0 ≤ beforeInput I 0 impulseFlow ω p := by
    rw [raw_eq]
    exact Finset.sum_nonneg fun _ _ => earlier_nonneg _ _ _
  rw [Real.norm_of_nonneg hp,Real.norm_of_nonneg hn,raw_eq,Finset.mul_sum]
  unfold pulse weighted
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (earlier_nonneg _ _ _)
  change rate k p.1 (I.time i ω).untopA ≤ _
  unfold rate
  split
  · exact le_rfl
  exact one_div_nonneg.mpr (width_pos k).le

/-- Pathwise L² convergence. No expectation of the start or the list is taken. -/
theorem free_square_limit (T : ℝ≥0) (I : Inserts F n) (ω : Ω) :
    Tendsto (fun k => ∫ p, (spread k I ω p - beforeInput I 0 impulseFlow ω p)^2
      ∂Clock.spaceTime T) atTop (𝓝 0) := by
  let f := beforeInput I 0 impulseFlow ω
  have hm := raw_mem T I ω
  have h := tendsto_integral_of_dominated_convergence (μ := Clock.spaceTime T)
      (F := fun k p => (spread k I ω p - f p)^2) (f := fun _ => (0:ℝ))
      (fun p => f p ^ 2)
      (fun k => (((spread_meas k I ω).aestronglyMeasurable.sub
        hm.aestronglyMeasurable).pow 2)) hm.integrable_sq
  have hb : ∀ k, ∀ᵐ p ∂Clock.spaceTime T, ‖(spread k I ω p - f p)^2‖ ≤ f p ^ 2 := by
    intro k
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hx : spread k I ω p ∈ Icc 0 (f p) := spread_bound k I ω p
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2),sq_nonneg (spread k I ω p)]
  specialize h hb (ae_of_all _ fun p => by
    apply tendsto_const_nhds.congr'
    filter_upwards [spread_exact I ω p] with k hk
    simp [f,hk])
  simpa only [integral_zero,f] using h

def prior (k : ℕ) (I : Inserts F n) (ω : Ω) (t : ℝ≥0)
    (φ : Time → FiniteMeasure ℝ → ℝ) :=
  ∑ i, if I.time i ω < (t : Time)
    then frac k t (I.time i ω).untopA * φ (I.time i ω) (I.mass i ω) else 0

theorem terminal_exact (I : Inserts F n) (ω : Ω) (t : ℝ≥0)
    (φ : Time → FiniteMeasure ℝ → ℝ) :
    ∀ᶠ k in atTop, prior k I ω t φ +
      (∑ i, if I.time i ω = (t : Time) then φ t (I.mass i ω) else 0) =
      impulseRead t I φ ω := by
  have hi : ∀ᶠ k in atTop, ∀ i, I.time i ω < (t : Time) →
      frac k t (I.time i ω).untopA = 1 := by
    apply eventually_all.mpr
    intro i
    by_cases h : I.time i ω < (t : Time)
    · have hc : ((I.time i ω).untopA : Time) = I.time i ω := by
        rw [WithTop.untopA_eq_untop (ne_top_of_lt h),WithTop.coe_untop]
      filter_upwards [frac_one (NNReal.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp (hc.trans_lt h)))]
        with k hk
      exact fun _ => hk
    exact Eventually.of_forall fun _ he => (h he).elim
  filter_upwards [hi] with k hk
  rw [impulse_split]
  unfold prior
  refine congrArg (· + _) (Finset.sum_congr rfl ?_)
  intro i _
  by_cases h : I.time i ω < (t : Time)
  · rw [if_pos h,if_pos h,hk i h,one_mul]
  rw [ite_eq_right h,ite_eq_right h]

end OrderChain.Impulse

#check OrderChain.Impulse.weighted_order
#check OrderChain.Impulse.free_square_limit
#check OrderChain.Impulse.terminal_exact
#print axioms OrderChain.Impulse.free_pulse
#print axioms OrderChain.Impulse.free_order
#print axioms OrderChain.Impulse.pulse_square
#print axioms OrderChain.Impulse.free_square_limit
#print axioms OrderChain.Impulse.terminal_exact
