import KilledPath45
import Unified.Theory07.WindowComposition

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10.Window
open Unified.Theory07.Killing (Wiener Wiener_brownian Wiener_split past future past_meas future_meas)
set_option maxHeartbeats 1000000

/-- The graph retains the previous domain at a cut. A finite enlargement
adds an open cylinder strictly to the right of that cut. -/
structure Calendar45 where
  graph : Set (ℝ≥0 × ℝ)
  opened : IsOpen graph

namespace Calendar45

def fixed (V : Window) : Calendar45 :=
  ⟨Prod.snd ⁻¹' V.V,V.opened.preimage continuous_snd⟩

def enlarge (A : Calendar45) (l : ℝ≥0) (V : Window) : Calendar45 :=
  ⟨A.graph ∪ (Ioi l ×ˢ V.V),A.opened.union (isOpen_Ioi.prod V.opened)⟩

variable (A : Calendar45) {V : Window} {s t l r : ℝ≥0}

def stays (s t : ℝ≥0) (x : ℝ) : Set Traj :=
  {w | ∀ q ≤ t-s, (s+q,x+w q) ∈ A.graph}

def prob (t : ℝ≥0) (p : ℝ≥0 × ℝ) := Wiener (A.stays p.1 t p.2)
def weight (t : ℝ≥0) (p : ℝ≥0 × ℝ) := (A.prob t p).toReal

theorem joint_open (t : ℝ≥0) :
    IsOpen {z : (ℝ≥0 × ℝ) × Traj | z.2 ∈ A.stays z.1.1 t z.1.2} := by
  let g := fun z : ((ℝ≥0 × ℝ) × Traj) × Icc (0:ℝ≥0) 1 =>
    (z.1.1.1 + z.2.val * (t-z.1.1.1),z.1.1.2 + z.1.2 (z.2.val * (t-z.1.1.1)))
  have hg : Continuous g := by unfold g; fun_prop
  have he : {z : (ℝ≥0 × ℝ) × Traj | z.2 ∈ A.stays z.1.1 t z.1.2}ᶜ =
      Prod.fst '' (g ⁻¹' A.graphᶜ) := by
    ext z
    rw [mem_compl_iff,mem_ofPred_eq]
    have h : z.2 ∈ A.stays z.1.1 t z.1.2 ↔
        ∀ u : Icc (0:ℝ≥0) 1, g (z,u) ∈ A.graph := by
      constructor
      · intro h u
        exact h _ (mul_le_of_le_one_left (by positivity) u.property.2)
      intro h q hq
      have hr : q ∈ Set.range (fun u : Icc (0:ℝ≥0) 1 => u.val * (t-z.1.1)) := by
        rw [Unified.Theory07.Killing.parametrization]
        exact hq
      obtain ⟨u,rfl⟩ := hr
      exact h u
    rw [h,not_forall]
    simp
  rw [← isClosed_compl_iff,he]
  exact isClosedMap_fst_of_compactSpace _ (A.opened.isClosed_compl.preimage hg)

theorem prob_meas (t : ℝ≥0) : Measurable (A.prob t) :=
  measurable_measure_prodMk_left (A.joint_open t).measurableSet

theorem weight_meas (t : ℝ≥0) : Measurable (A.weight t) :=
  (A.prob_meas t).ennreal_toReal

theorem weight_nonneg (t : ℝ≥0) (p : ℝ≥0 × ℝ) : 0 ≤ A.weight t p := ENNReal.toReal_nonneg

theorem weight_bound (t : ℝ≥0) (p : ℝ≥0 × ℝ) : ‖A.weight t p‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (A.weight_nonneg t p)]
  have h : A.prob t p ≤ 1 := prob_le_one
  exact (ENNReal.toReal_mono ENNReal.one_ne_top h).trans_eq ENNReal.toReal_one

theorem weight_support (t : ℝ≥0) (p : ℝ≥0 × ℝ) (hp : p ∉ A.graph) : A.weight t p = 0 := by
  have he : ∀ᵐ w ∂Wiener, w ∉ A.stays p.1 t p.2 := by
    filter_upwards [Wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw h
    change w 0 = 0 at hw
    exact hp (by simpa [hw] using h 0 bot_le)
  have hz : Wiener (A.stays p.1 t p.2) = 0 := by simpa using ae_iff.mp he
  simp [weight,prob,hz]

theorem weight_now {x : ℝ} (hx : (s,x) ∈ A.graph) : A.weight s (s,x) = 1 := by
  have he : A.stays s s x =ᵐ[Wiener] univ := by
    filter_upwards [Wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw
    change w 0 = 0 at hw
    simp [stays,hw,hx]
  simp [weight,prob,measure_congr he]

/-- For a starting point inside the current open section no boundary
regularity or density of the starting measure is needed. -/
theorem weight_right {x : ℝ} (hx : (s,x) ∈ A.graph) :
    Tendsto (fun t => A.weight t (s,x)) (𝓝[≥] s) (𝓝 1) := by
  let f := fun t => (A.stays s t x).indicator (fun _ => (1:ℝ))
  have hm (t) : MeasurableSet (A.stays s t x) :=
    measurable_prodMk_left (x := (s,x)) (A.joint_open t).measurableSet
  have lim : Tendsto (fun t => ∫ w, f t w ∂Wiener) (𝓝[≥] s)
      (𝓝 (∫ _ : Traj, (1:ℝ) ∂Wiener)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (Eventually.of_forall fun t => (measurable_const.indicator (hm t)).aestronglyMeasurable)
      (Eventually.of_forall fun t => ae_of_all _ fun w => ?_) (integrable_const _) ?_
    · simp only [f,indicator]
      split <;> simp
    filter_upwards [Wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw
    change w 0 = 0 at hw
    have hg : Continuous (fun q => (s+q,x+w q)) := by fun_prop
    have ev : ∀ᶠ q in 𝓝 (0:ℝ≥0), (s+q,x+w q) ∈ A.graph :=
      (hg.tendsto 0) (A.opened.mem_nhds (by simpa [hw] using hx))
    obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp ev
    have hd : Tendsto (fun t : ℝ≥0 => ((t-s:ℝ≥0) : ℝ)) (𝓝[≥] s) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ≥0 => ((t-s:ℝ≥0) : ℝ)) by
        fun_prop).continuousWithinAt (s := Ici s) (x := s) |>.tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hd.eventually (gt_mem_nhds hδ)] with t ht
    have hs : w ∈ A.stays s t x := by
      intro q hq
      apply hb
      simpa [NNReal.dist_eq,Real.dist_eq] using (NNReal.coe_le_coe.mpr hq).trans_lt ht
    exact (indicator_of_mem hs (fun _ => (1:ℝ))).symm
  simp only [integral_const,probReal_univ,one_smul] at lim
  exact lim.congr' (Eventually.of_forall fun t => integral_indicator_one (hm t))

structure Flat (A : Calendar45) (l r : ℝ≥0) (V : Window) : Prop where
  left : ∀ x, (l,x) ∈ A.graph → x ∈ V.V
  inside : ∀ q ∈ Ioc l r, ∀ x, (q,x) ∈ A.graph ↔ x ∈ V.V

theorem enlarge_flat (h : ∀ p ∈ A.graph, p.2 ∈ V.V) (l r : ℝ≥0) :
    (A.enlarge l V).Flat l r V := by
  constructor
  · intro x hx
    rcases hx with hx | hx
    · exact h _ hx
    exact (lt_irrefl l hx.1).elim
  intro q hq x
  exact ⟨fun hq' => hq'.elim (h _) (fun e => e.2), fun e => Or.inr ⟨hq.1,e⟩⟩

theorem cut_stays (hs : s ≤ r) (hr : r ≤ t) (x : ℝ) (w : Traj) :
    w ∈ A.stays s t x ↔ Unified.Theory07.Killing.past (r-s) w ∈ A.stays s r x ∧
      future (r-s) w ∈ A.stays r t (x + Unified.Theory07.Killing.past (r-s) w (r-s)) := by
  have e : t-s = (r-s)+(t-r) := by rw [add_comm,tsub_add_tsub_cancel hr hs]
  have he (q : ℝ≥0) :
      ((r+q,x + Unified.Theory07.Killing.past (r-s) w (r-s) + future (r-s) w q) : ℝ≥0 × ℝ) =
        (s+((r-s)+q),x+w ((r-s)+q)) := by
    change (r+q,x+w (min (r-s) (r-s)) + (w ((r-s)+q)-w (r-s))) = _
    rw [min_self,← add_assoc s,add_tsub_cancel_of_le hs]
    congr 1
    ring
  constructor
  · intro h
    constructor
    · intro q hq
      change (s+q,x+w (min q (r-s))) ∈ A.graph
      rw [min_eq_left hq]
      exact h _ (hq.trans (tsub_le_tsub_right hr _))
    intro q hq
    rw [he]
    exact h _ (by rw [e]; gcongr)
  rintro ⟨h,k⟩ q hq
  by_cases hq' : q ≤ r-s
  · have h' := h q hq'
    change (s+q,x+w (min q (r-s))) ∈ A.graph at h'
    rwa [min_eq_left hq'] at h'
  have hd : q-(r-s) ≤ t-r := tsub_le_iff_right.mpr (by rwa [add_comm,← e])
  have h' := k _ hd
  rw [he,add_tsub_cancel_of_le (le_of_not_ge hq')] at h'
  exact h'

/-- Split one actual Wiener trajectory at the prescribed elapsed time.
No independence of an extra random variable is assumed. -/
theorem split_weight (hs : s ≤ r) (hr : r ≤ t) (x : ℝ) :
    A.weight t (s,x) = ∫ w, (A.stays s r x).indicator
      (fun z => A.weight t (r,x+z (r-s))) w ∂Wiener := by
  let B : Set (Traj × Traj) :=
    {z | z.1 ∈ A.stays s r x ∧ z.2 ∈ A.stays r t (x + z.1 (r-s))}
  have hm : MeasurableSet (A.stays s r x) :=
    measurable_prodMk_left (x := (s,x)) (A.joint_open r).measurableSet
  have hB : MeasurableSet B := by
    have he : Measurable (fun z : Traj × Traj => ((r,x+z.1 (r-s)),z.2)) :=
      (measurable_const.prodMk (measurable_const.add
        ((ContinuousMap.measurable_eval _).comp measurable_fst))).prodMk measurable_snd
    exact (measurable_fst hm).inter (he (A.joint_open t).measurableSet)
  have he : A.stays s t x = (fun w => (Unified.Theory07.Killing.past (r-s) w,future (r-s) w)) ⁻¹' B := by
    ext w
    exact A.cut_stays hs hr x w
  have hG : Measurable (fun w : Traj => A.prob t (r,x+w (r-s))) :=
    (A.prob_meas t).comp (measurable_const.prodMk (measurable_const.add
      (ContinuousMap.measurable_eval _)))
  have hsplit : A.prob t (s,x) =
      ∫⁻ w, (A.stays s r x).indicator (fun z => A.prob t (r,x+z (r-s))) w ∂Wiener := by
    change Wiener (A.stays s t x) = _
    rw [he,← Measure.map_apply ((past_meas _).prodMk (future_meas _)) hB,
      Wiener_split,Measure.prod_apply hB,lintegral_map (measurable_measure_prodMk_left hB)
        (past_meas _)]
    apply lintegral_congr
    intro w
    have hp : Unified.Theory07.Killing.past (r-s) w ∈ A.stays s r x ↔ w ∈ A.stays s r x := by
      unfold stays
      simp only [mem_ofPred_eq]
      apply forall_congr'
      intro q
      apply forall_congr'
      intro hq
      simp [Unified.Theory07.Killing.past,min_eq_left hq]
    have hslice : Prod.mk (Unified.Theory07.Killing.past (r-s) w) ⁻¹' B =
        {v | w ∈ A.stays s r x ∧ v ∈ A.stays r t (x+w (r-s))} := by
      ext v
      change (Unified.Theory07.Killing.past (r-s) w ∈ A.stays s r x ∧
        v ∈ A.stays r t (x+Unified.Theory07.Killing.past (r-s) w (r-s))) ↔ _
      rw [hp]
      simp [Unified.Theory07.Killing.past]
    rw [hslice]
    by_cases h : w ∈ A.stays s r x
    · rw [indicator_of_mem h]
      simp [h,prob]
    rw [indicator_of_notMem h]
    simp [h]
  unfold weight
  rw [hsplit,← integral_toReal (hG.indicator hm).aemeasurable
    (ae_of_all _ fun w => by
      by_cases hw : w ∈ A.stays s r x
      · rw [indicator_of_mem hw]
        exact measure_lt_top _ _
      rw [indicator_of_notMem hw]
      exact ENNReal.zero_lt_top)]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ A.stays s r x <;> simp [hw]

theorem flat_test (g : A.Flat l r V) (hl : l ≤ s) (hs : s ≤ r) (hr : r ≤ t)
    (x : ℝ) (hx : s = l → (l,x) ∈ A.graph) :
    V.test Wiener r (fun y => A.weight t (r,y)) (s,x) = A.weight t (s,x) := by
  have hm : Measurable (fun y => A.weight t (r,y)) :=
    (A.weight_meas t).comp measurable_prodMk_left
  rw [V.killed_read45 hs x hm,A.split_weight hs hr x]
  let q : Lag := (((r-s:ℝ≥0):ℝ),x)
  change (∫ y, A.weight t (r,y) ∂(Wiener.restrict (V.live q)).map (endpoint q)) = _
  rw [integral_map (eval_meas q).aemeasurable hm.aestronglyMeasurable,
    ← integral_indicator (V.live_meas q)]
  apply integral_congr_ae
  filter_upwards [Wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw
  change w 0 = 0 at hw
  have e : w ∈ V.live q ↔ w ∈ A.stays s r x := by
    rw [V.live_iff]
    simp only [q,Real.toNNReal_coe,stays,mem_ofPred_eq]
    apply forall_congr'
    intro d
    apply forall_congr'
    intro hd
    have hsd : s+d ≤ r := by rw [add_comm]; exact (le_tsub_iff_right hs).mp hd
    by_cases h : l < s+d
    · exact (g.inside (s+d) ⟨h,hsd⟩ _).symm
    have hsl : s = l := le_antisymm ((show s ≤ s+d from le_self_add).trans (le_of_not_gt h)) hl
    have hd0 : d = 0 := by
      have h' : s + d ≤ l := le_of_not_gt h
      rw [hsl] at h'
      exact le_bot_iff.mp (le_of_add_le_add_left (by simpa using h' : l+d ≤ l+0))
    rw [hd0,hw,add_zero,add_zero,hsl]
    exact iff_of_true (g.left _ (hx hsl)) (hx hsl)
  by_cases hv : w ∈ V.live q
  · rw [indicator_of_mem hv,indicator_of_mem (e.mp hv)]
    simp [endpoint,q]
  rw [indicator_of_notMem hv,indicator_of_notMem (mt e.mpr hv)]

end Calendar45
end Unified.Theory10.Window
