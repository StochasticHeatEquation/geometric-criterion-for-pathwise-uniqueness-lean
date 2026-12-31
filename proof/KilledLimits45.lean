import KilledGrid45
import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Probability.Martingale.Convergence

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10.Window.Grid45
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {a b : ℝ}
    {z : ℝ≥0 → ℝ} {E : Set ℝ≥0} {t : ℝ≥0}

theorem up_right
    (ha : ∃ᶠ s in 𝓝[E ∩ Ioi t] t, z s < a)
    (hb : ∃ᶠ s in 𝓝[E ∩ Ioi t] t, b < z s) :
    ∀ n, ∃ u, crosses E z a b n u := by
  have hit (p : ℝ≥0 → Prop) (h : ∃ᶠ s in 𝓝[E ∩ Ioi t] t, p s) (u : ℝ≥0) (hu : t < u) :
      ∃ s ∈ E, t < s ∧ s < u ∧ p s := by
    obtain ⟨s,hs,⟨he,ht⟩,h'⟩ := (h.and_eventually
      (eventually_mem_nhdsWithin.and ((gt_mem_nhds hu).filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨s,he,ht,h',hs⟩
  have go (n : ℕ) (u : ℝ≥0) (hu : t < u) : crosses E z a b n u := by
    induction n generalizing u with
    | zero => trivial
    | succ n ih =>
      obtain ⟨q,hq,hq',hqu,hbq⟩ := hit _ hb u hu
      obtain ⟨p,hp,hp',hpq,hap⟩ := hit _ ha q hq'
      exact ⟨p,hp,q,hq,hpq,hqu,hap,hbq,ih p hp'⟩
  obtain ⟨u,hu⟩ := exists_gt t
  exact fun n => ⟨u,go n u hu⟩

theorem up_left
    (ha : ∃ᶠ s in 𝓝[E ∩ Iio t] t, z s < a)
    (hb : ∃ᶠ s in 𝓝[E ∩ Iio t] t, b < z s) :
    ∀ n, ∃ u, crosses E z a b n u := by
  have hit (p : ℝ≥0 → Prop) (h : ∃ᶠ s in 𝓝[E ∩ Iio t] t, p s) (u : ℝ≥0) (hu : u < t) :
      ∃ s ∈ E, u < s ∧ s < t ∧ p s := by
    obtain ⟨s,hs,⟨he,ht⟩,h'⟩ := (h.and_eventually
      (eventually_mem_nhdsWithin.and ((lt_mem_nhds hu).filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨s,he,h',ht,hs⟩
  have go (n : ℕ) : ∃ u < t, crosses E z a b n u := by
    induction n with
    | zero =>
      obtain ⟨s,_,_,h⟩ := (ha.and_eventually eventually_mem_nhdsWithin).exists
      exact ⟨s,h,trivial⟩
    | succ n ih =>
      obtain ⟨u,hu,hc⟩ := ih
      obtain ⟨p,hp,hup,hpt,hap⟩ := hit _ ha u hu
      obtain ⟨q,hq,hpq,hqt,hbq⟩ := hit _ hb p hpt
      obtain ⟨v,hqv,hvt⟩ := exists_between hqt
      refine ⟨v,hvt,p,hp,q,hq,hpq,hqv,hap,hbq,?_⟩
      cases n with
      | zero => trivial
      | succ n =>
        obtain ⟨x,hx,y,hy,hxy,hyu,hax,hby,hh⟩ := hc
        exact ⟨x,hx,y,hy,hxy,hyu.trans hup,hax,hby,hh⟩
  intro n
  obtain ⟨u,_,hh⟩ := go n
  exact ⟨u,hh⟩

abbrev denseTimes := range (denseSeq ℝ≥0)
abbrev right (t : ℝ≥0) := 𝓝[denseTimes ∩ Ioi t] t

theorem ae_limits (h : Supermartingale X F P) (hn : ∀ s ω, 0 ≤ X s ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∃ c, Tendsto (fun s => X s ω) (right t) (𝓝 c)) ∧
      (∃ c, Tendsto (fun s => X s ω) (𝓝[denseTimes ∩ Iio t] t) (𝓝 c)) := by
  have ha : ∀ᵐ ω ∂P, ∀ a b : ℚ, (a:ℝ) < b →
      ¬∀ n, ∃ u, crosses denseTimes (fun s => -X s ω) a b n u := by
    refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    by_cases hab : (a:ℝ) < b
    · exact (ae_cross h hn (denseSeq ℝ≥0) hab).mono fun ω hw _ => hw
    exact ae_of_all _ fun _ he => (hab he).elim
  filter_upwards [ha,ae_bounded h hn (denseSeq ℝ≥0)] with ω hw hb
  obtain ⟨k,hk⟩ := hb
  intro t
  have get (S : Set ℝ≥0)
      (hu : ∀ a b : ℝ, (∃ᶠ s in 𝓝[denseTimes ∩ S] t, -X s ω < a) →
        (∃ᶠ s in 𝓝[denseTimes ∩ S] t, b < -X s ω) →
        ∀ n, ∃ u, crosses denseTimes (fun s => -X s ω) a b n u) :
      ∃ c, Tendsto (fun s => X s ω) (𝓝[denseTimes ∩ S] t) (𝓝 c) := by
    have hz : ∃ c, Tendsto (fun s => -X s ω) (𝓝[denseTimes ∩ S] t) (𝓝 c) := by
      refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_ ?_ ?_
      · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hab ⟨h1,h2⟩
        exact hw a b hab (hu _ _ h1 h2)
      · exact ⟨0,eventually_map.mpr (Eventually.of_forall fun s => neg_nonpos.mpr (hn s ω))⟩
      · refine ⟨-(k:ℝ),eventually_map.mpr ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact neg_le_neg (hk s hs.1).le
    obtain ⟨c,hc⟩ := hz
    exact ⟨-c,by simpa only [neg_neg] using hc.neg⟩
  exact ⟨get (Ioi t) (fun _ _ => up_right),get (Iio t) (fun _ _ => up_left)⟩

instance right_neBot (t : ℝ≥0) : (right t).NeBot := by
  rw [right,← mem_closure_iff_nhdsWithin_neBot,inter_comm]
  have h : Dense denseTimes := denseRange_denseSeq ℝ≥0
  apply closure_minimal (h.open_subset_closure_inter isOpen_Ioi) isClosed_closure
  simp only [closure_Ioi,mem_Ici,le_refl]

def limit (z : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := limUnder (right t) z

theorem right_limit (hh : ∃ c, Tendsto z (right t) (𝓝 c)) :
    Tendsto z (right t) (𝓝 (limit z t)) := by
  obtain ⟨c,hc⟩ := hh
  rwa [limit,hc.limUnder_eq]

/-- An open side of t contains a right neighbourhood of every one of its
points. Thus taking a right limit preserves the one-sided limit there. -/
theorem side_limit (hr : ∀ s, Tendsto z (right s) (𝓝 (limit z s)))
    {U : Set ℝ≥0} (hu : IsOpen U) {y : ℝ}
    (hy : Tendsto z (𝓝[denseTimes ∩ U] t) (𝓝 y)) :
    Tendsto (limit z) (𝓝[U] t) (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨v,hv,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (Metric.tendsto_nhds.mp hy (ε/2) (half_pos hε))
  obtain ⟨w,hw,how,ht⟩ := mem_nhds_iff.mp hv
  filter_upwards [mem_nhdsWithin_of_mem_nhds (how.mem_nhds ht),self_mem_nhdsWithin] with s hs hs'
  have hb : limit z s ∈ Metric.closedBall y (ε/2) := by
    apply Metric.isClosed_closedBall.mem_of_tendsto (hr s)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (how.mem_nhds hs),
      mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hs'),self_mem_nhdsWithin] with r hrw hru hrd
    exact Metric.mem_closedBall.mpr (le_of_lt (hsub ⟨hw hrw,hrd.1,hru⟩))
  exact (Metric.mem_closedBall.mp hb).trans_lt (half_lt_self hε)

def paths (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) := limit (fun s => X s ω) t

theorem ae_paths (h : Supermartingale X F P) (hn : ∀ s ω, 0 ≤ X s ω) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => paths X t ω) ∧
      (∀ t, Tendsto (fun s => X s ω) (right t) (𝓝 (paths X t ω))) ∧
      ∀ t, 0 ≤ paths X t ω := by
  filter_upwards [ae_limits h hn] with ω hw
  have hr (t) := right_limit (hw t).1
  refine ⟨⟨fun t => side_limit hr isOpen_Ioi (hr t),?_⟩,hr,
    fun t => ge_of_tendsto' (hr t) fun s => hn s ω⟩
  intro t
  obtain ⟨c,hc⟩ := (hw t).2
  exact ⟨c,side_limit hr isOpen_Iio hc⟩

end Unified.Theory10.Window.Grid45
