/- Section Endpoint -/
import Dot03Bridge.Clock
import Unified.Local18.TraceTail
import Unified.MildSemigroup
import SHEClosed.Conditional.Jumps
import Mathlib.MeasureTheory.Constructions.Polish.Basic


open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified.Tail Unified.Local18.Backward
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge


open Unified SheTheorem SHEClosed.Conditional Unified.Local18.Backward.Pinned
open scoped BoundedContinuousFunction

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {T s : ℝ≥0} {x : ℝ}

/-- Joint measurability before the pole. Compare Actual/Profile.lean. -/
theorem back_measurable (ha : Adapted F X) (hs : s < T) :
    Measurable[(borel ℝ).prod (F T)] (fun p : ℝ × Ω => back X T p.1 s p.2) := by
  let : MeasurableSpace Ω := F T
  have hp : 0 < (T:ℝ)-s := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs)
  apply measurable_uncurry_of_continuous_of_measurable (u:=fun x => back X T x s)
  · intro ω
    rw [continuous_iff_continuousAt]
    intro x
    exact (HeatStart.joint_continuous (X s ω) hp x).comp (f:=fun y => ((T:ℝ)-s,y))
      (continuous_const.prodMk continuous_id).continuousAt
  intro x
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun y => heatKernel (T-s) (x-y),(continuous_heatKernel hp).comp
      (continuous_const.sub continuous_id)⟩ (heatKernel (T-s) 0) (by
        intro y z
        rw [Real.dist_eq,abs_le]
        dsimp
        constructor <;> linarith [heatKernel_nonneg (T-s) (x-y),heatKernel_nonneg (T-s) (x-z),
          heatKernel_le_at_zero hp (x-y),heatKernel_le_at_zero hp (x-z)])
  exact (pairing_measurable f).comp ((ha s).mono (F.mono hs.le) le_rfl)


/-- A fixed strictly increasing approach for the whole random field. -/
def seq (ht : 0 < T) := (exists_seq_strictMono_tendsto' ht).choose

theorem seq_spec (ht : 0 < T) :
    StrictMono (seq ht) ∧ (∀ n, seq ht n < T) ∧ Tendsto (seq ht) atTop (𝓝[<] T) := by
  obtain ⟨hm,hl,h⟩ := (exists_seq_strictMono_tendsto' ht).choose_spec
  exact ⟨hm,fun n => (hl n).2, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h
    (.of_forall fun n => (hl n).2)⟩

def reads (X : Paths.Process Ω) (ht : 0 < T) (n : ℕ) (p : Ω × ℝ) :=
  back X T p.2 (seq ht n) p.1

/-- The scalar limit is used only on the convergence set. In particular an
oscillating bounded sequence with positive liminf is assigned zero. -/
def finish (X : Paths.Process Ω) (ht : 0 < T) (ω : Ω) (x : ℝ) : ℝ :=
  let g (p : Ω × ℝ) := liminf (fun n => reads X ht n p) atTop
  {p | Tendsto (fun n => reads X ht n p) atTop (𝓝 (g p))}.indicator g (ω,x)

theorem finish_eq (X : Paths.Process Ω) (ht : 0 < T) {ω : Ω} {a : ℝ}
    (h : Tendsto (fun n => back X T x (seq ht n) ω) atTop (𝓝 a)) :
    finish X ht ω x = a := by
  have hh : Tendsto (fun n => reads X ht n (ω,x)) atTop (𝓝 a) := h
  unfold finish
  rw [indicator_of_mem (show (ω,x) ∈ {p | Tendsto (fun n => reads X ht n p) atTop
    (𝓝 (liminf (fun n => reads X ht n p) atTop))} from by
      simp only [mem_ofPred_eq,hh.liminf_eq]; exact hh)]
  exact hh.liminf_eq

theorem finish_failure (X : Paths.Process Ω) (ht : 0 < T) {ω : Ω}
    (h : ¬ ∃ a, Tendsto (fun n => back X T x (seq ht n) ω) atTop (𝓝 a)) :
    finish X ht ω x = 0 := by
  have hn : (ω,x) ∉ {p | Tendsto (fun n => reads X ht n p) atTop
    (𝓝 (liminf (fun n => reads X ht n p) atTop))} :=
      fun hm => h ⟨liminf (fun n => reads X ht n (ω,x)) atTop,hm⟩
  unfold finish
  rw [indicator_of_notMem hn]

theorem finish_nonneg (X : Paths.Process Ω) (ht : 0 < T) (ω : Ω) (x : ℝ) :
    0 ≤ finish X ht ω x := by
  by_cases h : ∃ a, Tendsto (fun n => back X T x (seq ht n) ω) atTop (𝓝 a)
  · obtain ⟨a,ha⟩ := h
    rw [finish_eq X ht ha]
    exact ge_of_tendsto ha (.of_forall fun n => HeatStart.nonneg _ _ _)
  rw [finish_failure X ht h]

private theorem flip_meas {A : Type*} [MeasurableSpace A] {f : ℝ × A → ℝ}
    (h : Measurable f) : Measurable (fun p : A × ℝ => f (p.2,p.1)) :=
  h.comp measurable_swap

set_option maxHeartbeats 800000 in
theorem reads_meas (ha : Adapted F X) (ht : 0 < T) (n : ℕ) :
    Measurable[(F T).prod (borel ℝ)] (reads X ht n) := by
  have hr := back_measurable ha ((seq_spec ht).2.1 n)
  let : MeasurableSpace Ω := F T
  unfold reads
  exact flip_meas hr

set_option maxHeartbeats 800000 in
theorem finish_meas (ha : Adapted F X) (ht : 0 < T) :
    Measurable[(F T).prod (borel ℝ)] (Function.uncurry (finish X ht)) := by
  have hr := reads_meas ha ht
  let : MeasurableSpace Ω := F T
  have hm := Measurable.liminf hr
  exact hm.indicator (MeasureTheory.measurableSet_tendsto_fun (l := atTop) hr hm)

def bridge (X : Paths.Process Ω) (ht : 0 < T) (x : ℝ) (s : ℝ≥0) (ω : Ω) :=
  if s < T then back X T x s ω else finish X ht ω x

def dropEvent (X : Paths.Process Ω) (ht : 0 < T) (x b : ℝ) :=
  {ω | (⨅ s : Icc (0:ℝ≥0) T, bridge X ht x s.val ω) ≤ b}

end Dot03Bridge
#check Dot03Bridge.finish_meas
#print axioms Dot03Bridge.seq_spec
#print axioms Dot03Bridge.finish_failure
#print axioms Dot03Bridge.finish_nonneg
#print axioms Dot03Bridge.finish_meas
end


/- Section Scale -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Tail Unified.Local18.Backward Unified.Local18.Backward.Pinned
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F G : Filtration ℝ≥0 m} {X : Paths.Process Ω}
    {μ : FiniteMeasure ℝ} {H : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {q γ β k x d w : ℝ} {K : ℝ≥0∞}

/-- Interior right continuity and nonnegative jumps of the physical heat probe. -/
def HeatPath (P : Measure Ω) (X : Paths.Process Ω) (T : ℝ≥0) (x : ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s < T →
    ContinuousWithinAt (fun t => back X T x t ω) (Ioi s) s ∧
    (0 < s → Function.leftLim (fun t => back X T x t ω) s ≤ back X T x s ω)

/-- The rescaled trace at a single pole. Equality only at deterministic times is needed.
d is the positive scale factor (T:ℝ)^k. -/
structure Normal (P : Measure Ω) (G : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (T : ℝ≥0) (x d : ℝ) (H : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted G H
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)
  left : ∀ᵐ ω ∂P, Tendsto (fun s => H s ω) (𝓝[<] 1) (𝓝 (H 1 ω))
  det : ∀ r : ℝ≥0, r < 1 → back X T x (T*r) =ᵐ[P] fun ω => d * H r ω

theorem scale_lt (ht : 0 < T) {r : ℝ≥0} (hr : r < 1) : T*r < T := by
  simpa using mul_lt_mul_of_pos_left hr ht

theorem times_lt (ht : 0 < T) (r : ℝ≥0) :
    Tendsto (fun s => T*s) (𝓝[<] r) (𝓝[<] (T*r)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_const.mul continuous_id).continuousWithinAt)
    (eventually_mem_nhdsWithin.mono fun _ hs => mul_lt_mul_of_pos_left hs ht)

theorem times_gt (ht : 0 < T) (r : ℝ≥0) :
    Tendsto (fun s => T*s) (𝓝[>] r) (𝓝[>] (T*r)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_const.mul continuous_id).continuousWithinAt)
    (eventually_mem_nhdsWithin.mono fun _ hs => mul_lt_mul_of_pos_left hs ht)

theorem Normal.all (h : Normal P G X T x d H) (ht : 0 < T) (path : HeatPath P X T x) :
    ∀ᵐ ω ∂P, ∀ r : ℝ≥0, r < 1 → back X T x (T*r) ω = d * H r ω := by
  have det (n : ℕ) : ∀ᵐ ω ∂P, denseSeq ℝ≥0 n < 1 →
      back X T x (T*denseSeq ℝ≥0 n) ω = d * H (denseSeq ℝ≥0 n) ω := by
    by_cases e : denseSeq ℝ≥0 n < 1
    · exact (h.det _ e).mono fun _ hw _ => hw
    exact .of_forall fun _ hn => (e hn).elim
  filter_upwards [path,h.cadlag,ae_all_iff.mpr det] with ω hp hc he r hr
  apply tendsto_nhds_unique_of_frequently_eq
    ((hp _ (scale_lt ht hr)).1.tendsto.comp (times_gt ht r))
    ((hc.isRightContinuous r).const_mul d)
  apply frequently_iff.mpr
  intro U hU
  obtain ⟨u,hu,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨_,⟨n,rfl⟩,h1,h2⟩ := (denseRange_denseSeq ℝ≥0).exists_between (lt_min hu hr)
  exact ⟨_,sub ⟨h1,(lt_min_iff.mp h2).1⟩,he n (lt_min_iff.mp h2).2⟩

theorem Normal.jump (h : Normal P G X T x d H) (ht : 0 < T) (hd : 0 < d)
    (path : HeatPath P X T x) :
    ∀ᵐ ω ∂P, ∀ r : ℝ≥0, 0 < r → r < 1 →
      Function.leftLim (fun t => H t ω) r ≤ H r ω := by
  filter_upwards [path,h.all ht path,h.cadlag] with ω hp he hc r hr hr'
  have : (𝓝[<] (T*r)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,mul_pos ht hr⟩
  have lim : Tendsto (fun t => back X T x t ω) (𝓝[<] (T*r))
      (𝓝 (d * Function.leftLim (fun t => H t ω) r)) := by
    have inv : Tendsto (fun t => t/T) (𝓝[<] (T*r)) (𝓝[<] r) := by
      have eq : T*r/T = r := by field_simp
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa only [eq] using
          (show Continuous (fun t : ℝ≥0 => t/T) by fun_prop).continuousWithinAt
            (x := T*r) (s := Iio (T*r)) |>.tendsto
      filter_upwards [self_mem_nhdsWithin] with t ht'
      exact (div_lt_iff₀ ht).mpr (by rw [mul_comm]; exact ht')
    refine (((hc.tendsto_nhdsLT_leftLim r).comp inv).const_mul d).congr' ?_
    filter_upwards [inv.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr'))]
      with t hl
    simpa [Function.comp_apply,mul_div_cancel₀ _ ht.ne'] using (he (t/T) hl).symm
  have hj := (hp _ (scale_lt ht hr')).2 (mul_pos ht hr)
  rw [leftLim_eq_of_tendsto lim,he r hr'] at hj
  exact le_of_mul_le_mul_left hj hd

theorem Normal.end_value (h : Normal P G X T x d H) (ht : 0 < T) (path : HeatPath P X T x) :
    ∀ᵐ ω ∂P, Tendsto (fun s => back X T x s ω) (𝓝[<] T) (𝓝 (finish X ht ω x)) ∧
      finish X ht ω x = d * H 1 ω := by
  have inv : Tendsto (fun t => t/T) (𝓝[<] T) (𝓝[<] (1:ℝ≥0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [div_self ht.ne'] using
        (show Continuous (fun t : ℝ≥0 => t/T) by fun_prop).continuousWithinAt
          (x := T) (s := Iio T) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (div_lt_one ht).mpr ht'
  filter_upwards [h.all ht path,h.left] with ω he hl
  have lim : Tendsto (fun t => back X T x t ω) (𝓝[<] T) (𝓝 (d * H 1 ω)) := by
    refine ((hl.comp inv).const_mul d).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t hlt
    simpa [Function.comp_apply,mul_div_cancel₀ _ ht.ne'] using
      (he (t/T) ((div_lt_one ht).mpr hlt)).symm
  have eq := finish_eq X ht (x := x) (ω := ω) (lim.comp (seq_spec ht).2.2)
  exact ⟨by rw [eq]; exact lim,eq⟩

end Dot03Bridge
#print axioms Dot03Bridge.Normal.all
#print axioms Dot03Bridge.Normal.jump
#print axioms Dot03Bridge.Normal.end_value
end


/- Section Physical -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Tail Unified.Local18.Backward Unified.Local18.Backward.Pinned
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F G : Filtration ℝ≥0 m} {X : Paths.Process Ω}
    {μ : FiniteMeasure ℝ} {H : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {q γ β k x d w : ℝ} {K : ℝ≥0∞}

theorem bridge_nonneg (X : Paths.Process Ω) (ht : 0 < T) (x : ℝ) (s : ℝ≥0) (ω : Ω) :
    0 ≤ bridge X ht x s ω := by
  unfold bridge
  split
  · exact HeatStart.nonneg _ _ _
  exact finish_nonneg _ _ _ _

theorem Normal.full (h : Normal P G X T x d H) (ht : 0 < T) (path : HeatPath P X T x) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s ≤ 1 → bridge X ht x (T*s) ω = d * H s ω := by
  filter_upwards [h.all ht path,h.end_value ht path] with ω he hl s hs
  rcases hs.eq_or_lt with rfl | lt
  · simpa only [bridge,mul_one,lt_self_iff_false,if_false] using hl.2
  rw [bridge,if_pos (scale_lt ht lt),he s lt]

theorem Normal.nonneg (h : Normal P G X T x d H) (ht : 0 < T)
    (hd : 0 < d) (path : HeatPath P X T x) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s ≤ 1 → 0 ≤ H s ω := by
  filter_upwards [h.full ht path] with ω he s hs
  apply nonneg_of_mul_nonneg_right _ hd
  rw [← he s hs]
  exact bridge_nonneg X ht x (T*s) ω

theorem Normal.init (h : Normal P G X T x d H)
    (hd : 0 < d) (hi : ∀ᵐ ω ∂P, X 0 ω = μ) :
    H 0 =ᵐ[P] fun _ => HeatStart.evolve μ T x / d := by
  filter_upwards [h.det 0 zero_lt_one,hi] with ω he hw
  simp only [back,mul_zero,hw,NNReal.coe_zero,sub_zero] at he
  exact (eq_div_iff hd.ne').mpr ((mul_comm _ _).trans he.symm)

theorem Normal.event_eq (h : Normal P G X T x d H) (ht : 0 < T)
    (hd : 0 < d) (path : HeatPath P X T x) (β w : ℝ) :
    dropEvent X ht x (β*w) =ᵐ[P] closedEvent H (β*(w/d)) := by
  apply eventuallyEqSet_iff.2
  have : Nonempty (Icc (0:ℝ≥0) T) := ⟨⟨0,le_rfl,ht.le⟩⟩
  have : Nonempty (Icc (0:ℝ≥0) 1) := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  filter_upwards [h.full ht path,h.nonneg ht hd path] with ω he hp
  let A := fun s : Icc (0:ℝ≥0) T => bridge X ht x s.val ω
  let B := fun r : Icc (0:ℝ≥0) 1 => H r.val ω
  have ba : BddBelow (range A) := ⟨0,by
    rintro _ ⟨s,rfl⟩; exact bridge_nonneg _ _ _ _ _⟩
  have bb : BddBelow (range B) := ⟨0,by
    rintro _ ⟨r,rfl⟩; exact hp _ r.property.2⟩
  have e : (iInf A)/d = iInf B := by
    apply le_antisymm
    · apply le_ciInf
      intro r
      apply (div_le_iff₀ hd).mpr
      rw [mul_comm]
      have hr : T*r.val ≤ T := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left r.property.2 ht.le
      exact (ciInf_le ba ⟨T*r.val,bot_le,hr⟩).trans_eq (he r.val r.property.2)
    apply (le_div_iff₀ hd).mpr
    apply le_ciInf
    intro t
    have hr : t.val / T ≤ 1 := (div_le_one ht).mpr t.property.2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (ciInf_le bb ⟨_,bot_le,hr⟩) hd.le).trans_eq
      (by simpa only [mul_div_cancel₀ _ ht.ne',A,B] using (he _ hr).symm)
  change iInf A ≤ β*w ↔ iInf B ≤ β*(w/d)
  rw [← e, ← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right hd).symm

variable [IsProbabilityMeasure P] [G.IsComplete P] [G.IsRightContinuous]

theorem Normal.physical (h : Normal P G X T x ((T:ℝ)^k) H)
    (ht : 0 < T) (hi : ∀ᵐ ω ∂P, X 0 ω = μ) (path : HeatPath P X T x)
    (hq : 1 < q) (hg : γ ∈ Ioo (0:ℝ) 1) (hk : K ≠ ∞)
    (bound : MomentBound P G H q γ K) (hb : β ∈ Ioo (0:ℝ) 1) :
    let w := HeatStart.evolve μ T x
    (∀ᵐ ω ∂P, Tendsto (fun s => back X T x s ω) (𝓝[<] T) (𝓝 (finish X ht ω x))) ∧
    MeasurableSet[G 1] (dropEvent X ht x (β*w)) ∧
    P.real (dropEvent X ht x (β*w)) ≤
      2 * Real.exp (-rate β (K.toReal^(1/q)) * (w/(T:ℝ)^k)^(1-γ)) := by
  intro w
  have hd := Real.rpow_pos_of_pos (NNReal.coe_pos.mpr ht) k
  have rg := h.cadlag.and (h.nonneg ht hd path)
  have hw := div_nonneg (HeatStart.nonneg μ T x) hd.le
  obtain ⟨m,b⟩ := from_clock h.adapted rg (h.init hd hi) hw
    (h.jump ht hd path) h.left hq hg hk bound hb
  have eq := h.event_eq ht hd path β w
  refine ⟨(h.end_value ht path).mono fun _ hw => hw.1,
    Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) m eq,?_⟩
  rw [measureReal_def,measure_congr eq]
  exact b

end Dot03Bridge
#check Dot03Bridge.Normal.physical
#print axioms Dot03Bridge.Normal.event_eq
#print axioms Dot03Bridge.Normal.physical
end


/- Section Fatou -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Tail Unified.Local18.Backward Unified.Local18.Backward.Pinned
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F G : Filtration ℝ≥0 m} {X : Paths.Process Ω}
    {μ : FiniteMeasure ℝ} {H : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {q γ β k x d w : ℝ} {K : ℝ≥0∞}

open SheTheorem
open scoped BoundedContinuousFunction

variable {v : ℝ≥0}

def rho (X : Paths.Process Ω) (ht : 0 < T) (ω : Ω) (y : ℝ) :=
  ENNReal.ofReal (finish X ht ω y)

def kern (v : ℝ≥0) (x y : ℝ) := ENNReal.ofReal (heatKernel v (x-y))

theorem kern_meas (hv : 0 < v) (x : ℝ) : Measurable (kern v x) :=
  ((continuous_heatKernel (NNReal.coe_pos.mpr hv)).comp
    (continuous_const.sub continuous_id)).measurable.ennreal_ofReal

theorem smoothed (ν : FiniteMeasure ℝ) (hv : 0 < v)
    {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (HeatStart.evolve ν r y) * kern v x y) =
    ENNReal.ofReal (HeatStart.evolve ν ((v:ℝ)+r) x) := by
  have hp := NNReal.coe_pos.mpr hv
  have hi : Integrable (fun y => heatKernel v (x-y) * HeatStart.evolve ν r y) := by
    refine ((HeatStart.integrable ν hr).const_mul (heatKernel v 0)).mono' ?_ ?_
    · exact (((continuous_heatKernel hp).comp (continuous_const.sub continuous_id)).mul
        (Mild.evolve_bounded ν hr).1).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _) (HeatStart.nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_right (heatKernel_le_at_zero hp _) (HeatStart.nonneg _ _ _)
  rw [← HeatStart.semigroup ν hp hr,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => mul_nonneg (heatKernel_nonneg _ _) (HeatStart.nonneg _ _ _))]
  exact lintegral_congr fun y => by rw [ENNReal.ofReal_mul (heatKernel_nonneg _ _), mul_comm]; rfl

theorem meas_finish (ha : Adapted F X) (ht : 0 < T) :
    Measurable (Function.uncurry (finish X ht)) :=
  (finish_meas ha ht).mono (MeasurableSpace.prod_mono (F.le T) le_rfl) le_rfl

theorem meas_rho (ha : Adapted F X) (ht : 0 < T) :
    Measurable (Function.uncurry (rho X ht)) := (meas_finish ha ht).ennreal_ofReal

variable [IsProbabilityMeasure P]

theorem ae_seq (ha : Adapted F X) (ht : 0 < T)
    (hl : ∀ y, ∀ᵐ ω ∂P, Tendsto (fun t => back X T y t ω) (𝓝[<] T) (𝓝 (finish X ht ω y))) :
    ∀ᵐ ω ∂P, ∀ᵐ y ∂(volume : Measure ℝ),
      Tendsto (fun n => reads X ht n (ω,y)) atTop (𝓝 (finish X ht ω y)) := by
  have hm (n) : Measurable (reads X ht n) :=
    (reads_meas ha ht n).mono (MeasurableSpace.prod_mono (F.le T) le_rfl) le_rfl
  apply (Measure.ae_ae_comm (p := fun ω y =>
    Tendsto (fun n => reads X ht n (ω,y)) atTop (𝓝 (finish X ht ω y)))
    (MeasureTheory.measurableSet_tendsto_fun hm (meas_finish ha ht))).mpr
  filter_upwards with y
  filter_upwards [hl y] with ω hw
  exact hw.comp (seq_spec ht).2.2

theorem rho_finite (ha : Adapted F X) (ht : 0 < T)
    (hm : ∀ y, (∫⁻ ω, rho X ht ω y ∂P) = ENNReal.ofReal (HeatStart.evolve μ T y)) :
    ∀ᵐ ω ∂P, (∫⁻ y, rho X ht ω y) < ∞ := by
  refine ae_lt_top (meas_rho ha ht).lintegral_prod_right ?_
  rw [lintegral_lintegral_swap (meas_rho ha ht).aemeasurable]
  simp_rw [hm]
  rw [← ofReal_integral_eq_lintegral_ofReal (HeatStart.integrable μ (NNReal.coe_pos.mpr ht))
    (ae_of_all _ fun _ => HeatStart.nonneg _ _ _)]
  exact ENNReal.ofReal_ne_top

theorem smooth_le (ha : Adapted F X) (ht : 0 < T) (hv : 0 < v)
    (hl : ∀ y, ∀ᵐ ω ∂P, Tendsto (fun t => back X T y t ω) (𝓝[<] T) (𝓝 (finish X ht ω y)))
    (hfuture : ∀ᵐ ω ∂P, ∃ a : ℝ, Tendsto (fun s => back X (v+T) x s ω)
        (𝓝[<] T) (𝓝 a) ∧ a ≤ HeatStart.evolve (X T ω) v x) :
    (fun ω => ∫⁻ y, rho X ht ω y * kern v x y) ≤ᵐ[P]
      fun ω => ENNReal.ofReal (HeatStart.evolve (X T ω) v x) := by
  filter_upwards [ae_seq ha ht hl,hfuture] with ω hw hlim
  obtain ⟨a,hlim,hle⟩ := hlim
  let f (n : ℕ) (y : ℝ) := ENNReal.ofReal (reads X ht n (ω,y)) * kern v x y
  have hn (n) : 0 < (T:ℝ)-seq ht n := sub_pos.mpr (NNReal.coe_lt_coe.mpr ((seq_spec ht).2.1 n))
  have mf (n) : Measurable (f n) :=
    (Mild.evolve_bounded (X (seq ht n) ω) (hn n)).1.measurable.ennreal_ofReal.mul (kern_meas hv x)
  have eq (n) : (∫⁻ y, f n y) = ENNReal.ofReal (back X (v+T) x (seq ht n) ω) := by
    simpa only [f,reads,back,NNReal.coe_add,add_sub_assoc] using
      smoothed (X (seq ht n) ω) hv (hn n) x
  have lim : Tendsto (fun n => ∫⁻ y, f n y) atTop (𝓝 (ENNReal.ofReal a)) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hlim.comp (seq_spec ht).2.2)).congr fun n => (eq n).symm
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
  rw [← lim.liminf_eq]
  refine le_trans ?_ (lintegral_liminf_le mf)
  apply lintegral_mono_ae
  filter_upwards [hw] with y hy
  have l : Tendsto (fun n => f n y) atTop (𝓝 (rho X ht ω y * kern v x y)) := by
    have h0 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hy.const_mul (heatKernel v (x-y)))
    simp only [Function.comp_def, ENNReal.ofReal_mul (heatKernel_nonneg _ _)] at h0
    simpa only [f,rho,kern,mul_comm] using h0
  exact l.liminf_eq.ge

set_option maxHeartbeats 800000 in
theorem smooth_eq (ha : Adapted F X) (ht : 0 < T) (hv : 0 < v)
    (hm : ∀ y, (∫⁻ ω, rho X ht ω y ∂P) = ENNReal.ofReal (HeatStart.evolve μ T y))
    (hs : (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X T ω) v x) ∂P)
      = ENNReal.ofReal (HeatStart.evolve μ ((v:ℝ)+T) x))
    (hle : (fun ω => ∫⁻ y, rho X ht ω y * kern v x y) ≤ᵐ[P]
      fun ω => ENNReal.ofReal (HeatStart.evolve (X T ω) v x)) :
    (fun ω => ∫⁻ y, rho X ht ω y * kern v x y) =ᵐ[P]
      fun ω => ENNReal.ofReal (HeatStart.evolve (X T ω) v x) := by
  have mb : Measurable (fun ω => HeatStart.evolve (X T ω) v x) := by
    have me : Measurable (fun z : ℝ × Ω => back X (v+T) z.1 T z.2) :=
      (back_measurable ha (show T < v+T from lt_add_of_pos_left _ hv)).mono
        (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
    simpa only [Function.comp_def,id_eq,back,NNReal.coe_add,add_sub_cancel_right] using
      me.comp ((measurable_const (a:=x)).prodMk measurable_id)
  have eq : (∫⁻ ω, ∫⁻ y, rho X ht ω y * kern v x y ∂volume ∂P)
      = ENNReal.ofReal (HeatStart.evolve μ ((v:ℝ)+T) x) := by
    rw [lintegral_lintegral_swap
      ((meas_rho ha ht).mul ((kern_meas hv x).comp measurable_snd)).aemeasurable]
    refine Eq.trans (lintegral_congr ?_) (smoothed μ hv (NNReal.coe_pos.mpr ht) x)
    intro y
    have m : Measurable (fun ω => rho X ht ω y) :=
      (meas_rho ha ht).of_uncurry_right
    rw [lintegral_mul_const _ m,hm]
  exact ae_eq_of_ae_le_of_lintegral_le hle (by rw [eq]; exact ENNReal.ofReal_ne_top)
    mb.ennreal_ofReal.aemeasurable (hs.trans eq.symm).le

end Dot03Bridge
#print axioms Dot03Bridge.rho_finite
#print axioms Dot03Bridge.smooth_le
#print axioms Dot03Bridge.smooth_eq
end


/- Section Density -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Tail Unified.Local18.Backward Unified.Local18.Backward.Pinned
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F G : Filtration ℝ≥0 m} {X : Paths.Process Ω}
    {μ : FiniteMeasure ℝ} {H : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {q γ β k x d w : ℝ} {K : ℝ≥0∞}

open SheTheorem SHEClosed.Conditional
open scoped BoundedContinuousFunction
variable {v : ℝ≥0}

theorem convolve_density (ν : FiniteMeasure ℝ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (he : ν.toMeasure = volume.withDensity f)
    (hv : 0 < v) (x : ℝ) :
    ENNReal.ofReal (HeatStart.evolve ν v x) = ∫⁻ y, f y * kern v x y := by
  unfold HeatStart.evolve
  rw [ofReal_integral_eq_lintegral_ofReal (HeatStart.slice_integrable ν (NNReal.coe_pos.mpr hv) x)
    (ae_of_all _ fun _ => heatKernel_nonneg _ _), he]
  exact lintegral_withDensity_eq_lintegral_mul _ hf (kern_meas hv x)

theorem heat_separates {ν ξ : FiniteMeasure ℝ} {v : ℕ → ℝ≥0}
    (hv : ∀ n, 0 < v n) (hl : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 0))
    (he : ∀ n i : ℕ, HeatStart.evolve ν (v n) (denseSeq ℝ i) =
      HeatStart.evolve ξ (v n) (denseSeq ℝ i)) : ν = ξ := by
  have eq (n) : HeatStart.evolve ν (v n) = HeatStart.evolve ξ (v n) := by
    have hp := NNReal.coe_pos.mpr (hv n)
    apply (denseRange_denseSeq ℝ).equalizer (Mild.evolve_bounded ν hp).1
      (Mild.evolve_bounded ξ hp).1
    exact funext (he n)
  obtain ⟨f,sep⟩ := separating_tests
  apply sep
  intro i
  have lim (η : FiniteMeasure ℝ) :
      Tendsto (fun n => ∫ y, HeatStart.evolve η (v n) y * f i y) atTop
        (𝓝 (∫ y, f i y ∂η)) := by
    have h := ((Mild.pair_heat_cont η (f i)).tendsto 0).comp hl
    simp only [Function.comp_def, Gaussian.pair,Mild.heat_zero] at h
    exact h.congr fun n => (Mild.pair_heat η (f i) (NNReal.coe_pos.mpr (hv n))).symm
  exact tendsto_nhds_unique (lim ν) ((lim ξ).congr fun n => by rw [eq n])

variable [IsProbabilityMeasure P]

set_option maxHeartbeats 800000 in
theorem identify (ha : Adapted F X) (ht : 0 < T)
    (hm : ∀ y, (∫⁻ ω, rho X ht ω y ∂P) = ENNReal.ofReal (HeatStart.evolve μ T y))
    (hl : ∀ y, ∀ᵐ ω ∂P, Tendsto (fun t => back X T y t ω) (𝓝[<] T) (𝓝 (finish X ht ω y)))
    (hs : ∀ v : ℝ≥0, 0 < v → ∀ x,
      (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X T ω) v x) ∂P) =
        ENNReal.ofReal (HeatStart.evolve μ ((v:ℝ)+T) x))
    (hfuture : ∀ v : ℝ≥0, 0 < v → ∀ x, ∀ᵐ ω ∂P,
      ∃ a : ℝ, Tendsto (fun s => back X (v+T) x s ω)
        (𝓝[<] T) (𝓝 a) ∧ a ≤ HeatStart.evolve (X T ω) v x) :
    ∀ᵐ ω ∂P, (X T ω).toMeasure = volume.withDensity (rho X ht ω) := by
  let v (n : ℕ) : ℝ≥0 := 1 / ((n:ℝ≥0) + 1)
  have hv (n) : 0 < v n := by unfold v; positivity
  have lim : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 0) := by
    simpa [v] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have eq (n i : ℕ) := smooth_eq ha ht (hv n) hm (hs _ (hv n) (denseSeq ℝ i))
    (smooth_le ha ht (hv n) hl (hfuture _ (hv n) _))
  filter_upwards [rho_finite ha ht hm,ae_all_iff.mpr (fun n => ae_all_iff.mpr (eq n))]
    with ω hf he
  let ν : FiniteMeasure ℝ := ⟨volume.withDensity (rho X ht ω),⟨by
    rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]; exact hf⟩⟩
  suffices e : ν = X T ω from congrArg FiniteMeasure.toMeasure e.symm
  have mr : Measurable (rho X ht ω) := (meas_rho ha ht).of_uncurry_left
  refine heat_separates hv lim ?_
  intro n i
  apply (ENNReal.ofReal_eq_ofReal_iff (HeatStart.nonneg ν (v n) (denseSeq ℝ i))
    (HeatStart.nonneg (X T ω) (v n) (denseSeq ℝ i))).mp
  rw [convolve_density ν mr rfl (hv n)]
  exact he n i

end Dot03Bridge
#print axioms Dot03Bridge.heat_separates
#check Dot03Bridge.identify
#print axioms Dot03Bridge.identify
end


/- Section Descent -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Tail Unified.Local18.Backward Unified.Local18.Backward.Pinned
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F G : Filtration ℝ≥0 m} {X : Paths.Process Ω}
    {μ : FiniteMeasure ℝ} {H : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {q γ β k x d w : ℝ} {K : ℝ≥0∞}

variable [IsProbabilityMeasure P]

theorem Normal.mean (h : Normal P G X T x d H) (ht : 0 < T) (hd : 0 < d)
    (hi : ∀ᵐ ω ∂P, X 0 ω = μ) (path : HeatPath P X T x)
    (hm : Martingale H G P) {s : ℝ≥0} (hs : s ≤ 1) :
    (∫⁻ ω, ENNReal.ofReal (bridge X ht x (T*s) ω) ∂P) =
      ENNReal.ofReal (HeatStart.evolve μ T x) := by
  have e : (∫ ω, H s ω ∂P) = HeatStart.evolve μ T x / d := by
    rw [← integral_condExp (G.le 0) (f := H s) (μ := P),
      integral_congr_ae ((hm.condExp_ae_eq (show 0 ≤ s from bot_le)).trans (h.init hd hi))]
    simp
  have he : bridge X ht x (T*s) =ᵐ[P] fun ω => d * H s ω :=
    (h.full ht path).mono fun _ hw => hw s hs
  have hi' : Integrable (bridge X ht x (T*s)) P := ((hm.integrable s).const_mul d).congr he.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ (bridge_nonneg X ht x (T*s))),
      integral_congr_ae he,integral_const_mul,e,mul_div_cancel₀ _ hd.ne']

theorem Normal.future {v : ℝ≥0} (h : Normal P G X (v+T) x d H)
    (ht : 0 < T) (hv : 0 < v) (path : HeatPath P X (v+T) x) :
    ∀ᵐ ω ∂P, ∃ a : ℝ, Tendsto (fun s => back X (v+T) x s ω) (𝓝[<] T) (𝓝 a) ∧
      a ≤ HeatStart.evolve (X T ω) v x := by
  let R := v+T
  have hr : 0 < R := add_pos hv ht
  have htr : T < R := lt_add_of_pos_left _ hv
  have inv : Tendsto (fun t => t/R) (𝓝[<] T) (𝓝[<] (T/R)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (show Continuous (fun t : ℝ≥0 => t/R) by fun_prop).continuousWithinAt
    filter_upwards [self_mem_nhdsWithin] with t hs
    exact div_lt_div_of_pos_right hs hr
  have : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  filter_upwards [h.all hr path,h.cadlag,path] with ω he hc hp
  have lim : Tendsto (fun t => back X R x t ω) (𝓝[<] T)
      (𝓝 (d * Function.leftLim (fun s => H s ω) (T/R))) := by
    refine (((hc.tendsto_nhdsLT_leftLim _).comp inv).const_mul d).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t hs
    have he' : back X R x (R*(t/R)) ω = d * H (t/R) ω :=
      he _ ((div_lt_one hr).mpr ((mem_Iio.mp hs).trans htr))
    rw [mul_div_cancel₀ _ hr.ne'] at he'
    exact he'.symm
  refine ⟨_,lim,?_⟩
  have cmp := (hp T htr).2 ht
  rw [leftLim_eq_of_tendsto lim] at cmp
  simpa only [back,NNReal.coe_add,add_sub_cancel_right] using cmp

/-- Inputs from the unit backward estimate, for the rescaled ordinary solutions.
Only deterministic q-moments enter and one uniform q and K suffice. -/
def Source (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (k q γ : ℝ) (K : ℝ≥0∞) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∀ x : ℝ,
    ∃ (G : Filtration ℝ≥0 m) (H : ℝ≥0 → Ω → ℝ), G.IsComplete P ∧ G.IsRightContinuous ∧
      G 1 ≤ F T ∧ Normal P G X T x ((T:ℝ)^k) H ∧ Martingale H G P ∧ MomentBound P G H q γ K

theorem bridge_descent
    (ha : Adapted F X) (hi : ∀ᵐ ω ∂P, X 0 ω = μ)
    (path : ∀ T : ℝ≥0, 0 < T → ∀ x, HeatPath P X T x)
    (source : Source P F X k q γ K)
    (hq : 1 < q) (hg : γ ∈ Ioo (0:ℝ) 1) (hk : K ≠ ∞)
    (ht : 0 < T) (hb : β ∈ Ioo (0:ℝ) 1) :
    0 < rate β (K.toReal^(1/q)) ∧
    Measurable[(F T).prod (borel ℝ)] (Function.uncurry (finish X ht)) ∧
    (∀ᵐ ω ∂P, (X T ω).toMeasure = volume.withDensity (rho X ht ω)) ∧
    ∀ x : ℝ, let w := HeatStart.evolve μ T x; (∀ᵐ ω ∂P, Tendsto (fun s => back X T x s ω) (𝓝[<] T) (𝓝 (finish X ht ω x))) ∧
      MeasurableSet[F T] (dropEvent X ht x (β*w)) ∧
      P.real (dropEvent X ht x (β*w)) ≤
        2 * Real.exp (-rate β (K.toReal^(1/q)) * (w/(T:ℝ)^k)^(1-γ)) := by
  have descent (x : ℝ) :
      let w := HeatStart.evolve μ T x
      (∀ᵐ ω ∂P, Tendsto (fun s => back X T x s ω) (𝓝[<] T) (𝓝 (finish X ht ω x))) ∧
      MeasurableSet[F T] (dropEvent X ht x (β*w)) ∧
      P.real (dropEvent X ht x (β*w)) ≤
        2 * Real.exp (-rate β (K.toReal^(1/q)) * (w/(T:ℝ)^k)^(1-γ)) := by
    obtain ⟨G,H,hc,hr,hg',h,_,bound⟩ := source T ht x
    obtain ⟨lim,me,prob⟩ := h.physical ht hi (path T ht x) hq hg hk bound hb
    exact ⟨lim,hg' _ me,prob⟩
  refine ⟨rate_pos hb (by positivity),finish_meas ha ht,?_,descent⟩
  refine identify (μ := μ) ha ht ?_ (fun y => (descent y).1) ?_ ?_
  · intro y
    obtain ⟨_,_,_,_,_,h,hm,_⟩ := source T ht y
    simpa only [mul_one,bridge,lt_self_iff_false,if_false,rho] using
      h.mean ht (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr ht) k) hi (path T ht y) hm (le_refl 1)
  · intro v hv x
    have hr := add_pos hv ht
    obtain ⟨_,_,_,_,_,h,hm,_⟩ := source _ hr x
    have hs : T < v+T := lt_add_of_pos_left _ hv
    have eq := h.mean hr (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hr) k) hi
      (path _ hr x) hm ((div_lt_one hr).mpr hs).le
    simpa only [mul_div_cancel₀ _ hr.ne',bridge,if_pos hs,back,NNReal.coe_add,
      add_sub_cancel_right] using eq
  · intro v hv x
    have hr := add_pos hv ht
    obtain ⟨_,_,_,_,_,h,_,_⟩ := source _ hr x
    exact h.future ht hv (path _ hr x)

end Dot03Bridge
#check Dot03Bridge.bridge_descent
#print axioms Dot03Bridge.bridge_descent
end
