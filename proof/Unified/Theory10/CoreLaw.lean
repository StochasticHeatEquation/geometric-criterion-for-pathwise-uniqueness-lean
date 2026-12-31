import Unified.Theory10.CoreContent

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
open TopologicalSpace Unified.Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {S : ℝ≥0} {R : (ℝ → ℝ) → Ω → ℝ}

theorem ReadLaw.disjoint (h : ReadLaw P R) {s t : Set ℝ} (hs : s ∈ ringSets)
    (ht : t ∈ ringSets) (hd : Disjoint s t) :
    R (oneSet (s ∪ t)) =ᵐ[P] R (oneSet s) + R (oneSet t) := by
  rw [one_union hd]
  exact h.add (one_test (ring_meas hs)) (one_test (ring_meas ht))

theorem ReadLaw.empty (h : ReadLaw P R) : R (oneSet ∅) =ᵐ[P] 0 := by
  filter_upwards [h.disjoint ring_alg.empty_mem ring_alg.empty_mem (by simp)] with ω e
  simp only [union_empty,Pi.add_apply] at e
  rw [Pi.zero_apply]
  linarith

/-- For each *fixed* ring member it suffices to use one countable
exhaustion. A subsequence gives arbitrarily small residual readings. -/
theorem ReadLaw.inner (h : ReadLaw P R) {s : Set ℝ} (hs : s ∈ ringSets) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ t ∈ cores s, ENNReal.ofReal (R (oneSet (s \ t)) ω) ≤ ε := by
  obtain ⟨k,hk,ha,he⟩ := core_cover hs
  have hb : BP (fun n => oneSet (s \ k n)) (oneSet ∅) 1 := by
    refine ⟨fun n => (one_test (ring_meas (ring_alg.sdiff_mem hs (hk n).1))).1,
      fun n => one_bound _,(one_test MeasurableSet.empty).1,?_⟩
    intro x
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ s
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (he.symm ▸ hx : x ∈ ⋃ i, k i)
      filter_upwards [eventually_ge_atTop i] with n hn
      simp [oneSet,ha hn hi]
    filter_upwards with n
    simp [oneSet,hx]
  obtain ⟨j,_,ht⟩ := h.limit hb
  filter_upwards [ht,h.empty] with ω hw hz
  rw [hz,Pi.zero_apply] at hw
  have hl := (ENNReal.continuous_ofReal.tendsto _).comp hw
  rw [ENNReal.ofReal_zero] at hl
  intro ε hε
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  exact ⟨k (j n),hk _,hn.le⟩

theorem ReadLaw.content (h : ReadLaw P R)
    (hp : ∀ s ∈ ringSets, ∀ᵐ ω ∂P, 0 ≤ R (oneSet s) ω) :
    ∀ᵐ ω ∂P, CoreContent (fun s => R (oneSet s) ω) := by
  have ha : ∀ᵐ ω ∂P, ∀ s ∈ ringSets, ∀ t ∈ ringSets, Disjoint s t →
      R (oneSet (s ∪ t)) ω = R (oneSet s) ω + R (oneSet t) ω := by
    apply (ae_ball_iff ring_count).mpr
    intro s hs
    apply (ae_ball_iff ring_count).mpr
    intro t ht
    by_cases hd : Disjoint s t
    · exact (h.disjoint hs ht hd).mono fun _ hw _ => hw
    exact ae_of_all _ fun _ h' => (hd h').elim
  have hi := (ae_ball_iff ring_count).mpr fun _ hs => h.inner hs
  filter_upwards [h.empty,(ae_ball_iff ring_count).mpr hp,ha,hi] with ω hz hn hw he
  exact ⟨hz,hn,hw,he⟩

/-- A single adapted finite measure. The ring identity and total mass
hold on a common event. The arbitrary test identity is per test. -/
theorem represent_read [F.IsComplete P] (h : ReadLaw P R)
    (hm : ∀ s ∈ ringSets, Measurable[F S] (R (oneSet s)))
    (hp : ∀ s ∈ ringSets, ∀ᵐ ω ∂P, 0 ≤ R (oneSet s) ω) :
    ∃ Y : Ω → FiniteMeasure ℝ, Measurable[F S] Y ∧
      (∀ᵐ ω ∂P, (Y ω).toMeasure univ = ENNReal.ofReal (R 1 ω) ∧
        ∀ s ∈ ringSets, evaluate Y (oneSet s) ω = R (oneSet s) ω) ∧
      ∀ φ, BTest φ → evaluate Y φ =ᵐ[P] R φ := by
  classical
  let E := fun ω => CoreContent (fun s => R (oneSet s) ω)
  let Y := fun ω => if he : E ω then (core_extension he).choose else 0
  have he : ∀ᵐ ω ∂P, ∀ s ∈ ringSets,
      (Y ω).toMeasure s = ENNReal.ofReal (R (oneSet s) ω) := by
    filter_upwards [h.content hp] with ω hw
    dsimp only [Y]
    rw [dite_eq_left (show E ω from hw)]
    exact (core_extension hw).choose_spec
  have hr : ∀ᵐ ω ∂P, ∀ s ∈ ringSets, evaluate Y (oneSet s) ω = R (oneSet s) ω := by
    filter_upwards [he,(ae_ball_iff ring_count).mpr hp] with ω hw hn s hs
    simp only [evaluate,pair,oneSet,integral_indicator_one (ring_meas hs),Measure.real,
      hw s hs]
    exact ENNReal.toReal_ofReal (hn s hs)
  refine ⟨Y,ring_random ?_,?_,fun _ hf => h.agreement ((ae_ball_iff ring_count).mp hr) hf⟩
  · intro s hs A hA
    exact Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ((hm s hs).ennreal_ofReal hA)
      (he.mono fun ω hw => by simp only [mem_preimage,hw s hs])
  filter_upwards [he,hr] with ω hw hn
  exact ⟨by simpa [oneSet] using hw univ ring_alg.univ_mem,hn⟩

end Unified.Theory10
