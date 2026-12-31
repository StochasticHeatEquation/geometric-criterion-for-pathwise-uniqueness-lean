import Unified.Theory14.CandidateLayer

open MeasureTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Candidates

open Filter Topology

variable {D : Finset ℤ} {L : Model D} (G : Drift L) (R : ℝ)

variable {f : Profile} {w : List Tag} {p : Tag}

theorem prior_safe (f : Profile) (hw : Ordered w) {t : ℝ≥0} (ht : 0 < t)
    (hs : (t : WithTop ℝ≥0) ≤ crossing G R f w) :
    mass L (run G R (initial f) (prior t w)).2 < R := by
  have : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  obtain ⟨s,he,hl⟩ := ((prior_eventually w t).and
    (show ∀ᶠ s in 𝓝[<] t, s < t from self_mem_nhdsWithin)).exists
  rw [← he]
  exact lt_of_not_ge (mt (crossing_le G R f hw s).mpr
    ((WithTop.coe_lt_coe.mpr hl).trans_le hs).not_ge)

theorem at_mark (hw : Ordered w) (hp : p ∈ w) :
    through p.2.1 w = prior p.2.1 w ++ [p] := by
  have ht : p ∈ through p.2.1 w := List.mem_filter.mpr ⟨hp,decide_eq_true (le_refl p.2.1)⟩
  have hn : p ∉ prior p.2.1 w :=
    fun h => (lt_irrefl p.2.1) (of_decide_eq_true (List.mem_filter.mp h).2)
  rcases through_split p.2.1 hw with he | ⟨q,_,_,he⟩
  · exact (hn (he ▸ ht)).elim
  · rw [he,List.mem_append,List.mem_singleton] at ht
    have e := ht.resolve_left hn
    subst q
    exact he

theorem accepted_update (hf : Nonneg D f) (hw : Ordered w) (hp : p ∈ w)
    (ht : 0 < p.2.1) (hs : (p.2.1 : WithTop ℝ≥0) ≤ crossing G R f w)
    (ha : accept L (left G R f w p.2.1) p) :
    state G R f w p.2.1 = addMark L (left G R f w p.2.1) p := by
  let a := run G R (initial f) (prior p.2.1 w)
  have hr : mass L a.2 < R := prior_safe G R f hw ht hs
  have hv : left G R f w p.2.1 = evolve G a p.2.1 := by
    change value G R p.2.1 a = _
    rw [value,ite_eq_left hr]
  have hj : state G R f w p.2.1 = value G R p.2.1 (step G R a p) := by
    rw [state,at_mark hw hp,run,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl
  rw [hv] at ha
  have hx : Nonneg D (step G R a p).2 :=
    step_pos G R (run_pos G R (a := initial f) hf _) p
  rw [hj,hv]
  rw [step,ite_eq_left ⟨hr,ha⟩] at hx ⊢
  rw [value]
  split
  · simp only [evolve,tsub_self]
    exact G.zero _ hx
  · rfl

variable {Ω : Type} {T : ℝ≥0} {N : ℤ → Ω → Measure Raw} {ω : Ω}

/-- Every accepted point of the actual full-axis driver was scanned, with
its exact additive update. In particular this includes the crossing itself. -/
theorem arrival_update (hf : Nonneg D f) (h : Good L T (positive N) ω)
    (hp : p ∈ Dual.arrivals L N (stop G R T N f) (pre G R T N f) ω) :
    p ∈ records L T N R ω ∧
      post G R T N f (p.2.1,ω) = addMark L (pre G R T N f (p.2.1,ω)) p := by
  obtain ⟨hi,hn,ha,hq⟩ := hp
  have hpos : 1 ≤ positive N p.1 ω {p.2} := by rwa [singleton_eq ha]
  obtain ⟨ht,hz⟩ := h.1 (⟨p.1,hi⟩,p.2) hpos
  have hu : 0 < p.2.1 ∧ (p.2.1 : WithTop ℝ≥0) ≤ stop G R T N f ω := by
    by_contra bad
    rw [ite_eq_right bad,Pi.zero_apply,Real.zero_rpow (zero_lt_one.trans L.hα).ne',mul_zero] at hq
    exact ha.not_ge hq
  rw [ite_eq_left hu] at hq
  let w := records L T N R ω
  have hw : Ordered w := ordered_book L T (positive N) (cap L R) ω
  let a := run G R (initial f) (prior p.2.1 w)
  have hr : mass L a.2 < R := prior_safe G R f hw hu.1 hu.2
  have hc : accept L (left G R f w p.2.1) p := ⟨hi,hz,ha,hq⟩
  have hb : p.2.2.2 ≤ cap L R := by
    apply accept_bound G R (a := a) (p := p) (run_pos G R (a := initial f) hf _) hr
    change accept L (value G R p.2.1 a) p at hc
    rwa [value,ite_eq_left hr] at hc
  have hm := (h.full_mem R p).mpr ⟨hi,ht,hz,⟨ha,hb⟩,hn⟩
  exact ⟨hm,accepted_update G R hf hw hm hu.1 hu.2 hc⟩

open Unified.Theory14.Source Unified.Theory14.Source.Lift

/-- The null set does not depend on the initial state, level, or drift. -/
theorem source_updates [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Space D} (hy : MeasurePreserving Y P (law D (fullIntensity L T))) :
    ∀ᵐ ω ∂P, ∀ (G : Drift L) (R : ℝ) (f : Profile), Nonneg D f →
      ∀ p ∈ Dual.arrivals L (driver Y) (stop G R T (driver Y) f) (pre G R T (driver Y) f) ω,
      p ∈ records L T (driver Y) R ω ∧
        post G R T (driver Y) f (p.2.1,ω) = addMark L (pre G R T (driver Y) f (p.2.1,ω)) p := by
  filter_upwards [good_ae (axis_pull hy).toSite] with ω h G R f hf p hp
  exact arrival_update G R hf h hp

end Unified.Theory14.Candidates
