import Unified.Theory14.KilledBalance
import Mathlib.Analysis.Calculus.Deriv.Shift

open MeasureTheory Filter Topology Set Unified.Theory14 Unified.Theory14.Dual
open Unified.Theory14.Candidates
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {L : Model D} {Ω : Type} {N : ℤ → Ω → Measure Raw}
    {T : ℝ≥0} {ω : Ω} {f : Profile} {R : ℝ}

/-- The prefix of candidates is constant on a sufficiently small interval
to the right, including its left endpoint. -/
theorem through_right (w : List Tag) (t : ℝ≥0) :
    ∀ᶠ s in 𝓝[≥] t, through s w = through t w := by
  induction w with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons p w ih =>
    by_cases h : p.2.1 ≤ t
    · filter_upwards [ih,self_mem_nhdsWithin] with s he hs
      have hp : p.2.1 ≤ s := h.trans hs
      simp only [through] at he ⊢
      simp [he,h,hp]
    · filter_upwards [ih,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))] with s he hs
      have hp : ¬ p.2.1 ≤ s := (show s < p.2.1 from hs).not_ge
      simp only [through] at he ⊢
      simp [he,h,hp]

theorem state_right (L : Model D) (R : ℝ) (f : Profile) (w : List Tag) (t : ℝ≥0) :
    ContinuousWithinAt (state (Killed.drift L) R f w) (Ici t) t := by
  let G := Killed.drift L
  let a := run G R (initial f) (through t w)
  have hm : Continuous (fun s => value G R s a) := by
    by_cases h : mass L a.2 < R
    · simp only [value,ite_eq_left h,evolve]
      exact (Killed.move_cont L a.2).comp (continuous_id.sub continuous_const)
    · simp only [value,ite_eq_right h]
      exact continuous_const
  refine (hm.continuousWithinAt (x := t) (s := Ici t)).tendsto.congr' ?_
  filter_upwards [through_right w t] with s he
  rw [state,he]

/-- The preceding accepted stamp is strictly earlier at any positive
time, including a rejected candidate time. -/
theorem prior_stamp (G : Drift L) (R : ℝ) (f : Profile) (w : List Tag)
    {t : ℝ≥0} (ht : 0 < t) :
    (run G R (initial f) (prior t w)).1 < t := by
  have : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  obtain ⟨s,he,hs⟩ := ((prior_eventually w t).and
    (show ∀ᶠ s in 𝓝[<] t, s < t from self_mem_nhdsWithin)).exists
  rw [← he]
  exact lt_of_le_of_lt (stamp_bound G R (a := initial f) (t := s) zero_le
    (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)) hs

/-- A rejected candidate does not reset the time or value in memory. -/
theorem no_arrival_memory (G : Drift L) (R : ℝ) (f : Profile)
    (h : Good L T (positive N) ω) {t : ℝ≥0} (ht : 0 < t)
    (hs : (t : WithTop ℝ≥0) ≤ stop G R T N f ω)
    (none : ∀ p ∈ arrivals L N (stop G R T N f) (pre G R T N f) ω, p.2.1 ≠ t) :
    let w := records L T N R ω
    run G R (initial f) (through t w) = run G R (initial f) (prior t w) := by
  classical
  let w := records L T N R ω
  have hw : Ordered w := ordered_book L T (positive N) (cap L R) ω
  change run G R (initial f) (through t w) = run G R (initial f) (prior t w)
  rcases through_split t hw with he | ⟨p,hp,hpt,he⟩
  · rw [he]
  let a := run G R (initial f) (prior t w)
  have reject : ¬ (mass L a.2 < R ∧ accept L (evolve G a p.2.1) p) := by
    rintro ⟨hb,hac⟩
    refine none p ?_ hpt
    refine ⟨hac.1,((h.full_mem R p).mp hp).2.2.2.2,hac.2.2.1,?_⟩
    rw [hpt,ite_eq_left ⟨ht,hs⟩]
    have hp' : pre G R T N f (t,ω) = evolve G a t := by
      change value G R t a = _
      rw [value,ite_eq_left hb]
    rw [hp',← hpt]
    exact hac.2.2.2
  rw [he,run,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change step G R a p = a
  rw [step,ite_eq_right reject]

/-- Away from accepted marks there is a common last accepted memory
on both sides of the observation time. -/
theorem coordinate_derivative (R : ℝ) (f : Profile)
    (h : Good L T (positive N) ω) {r : ℝ} (hr : 0 < r)
    (hs : (r.toNNReal : WithTop ℝ≥0) ≤ stop (Killed.drift L) R T N f ω)
    (none : ∀ p ∈ arrivals L N (stop (Killed.drift L) R T N f)
      (pre (Killed.drift L) R T N f) ω, (p.2.1 : ℝ) ≠ r)
    (i : ℤ) (hi : i ∈ D) :
    HasDerivAt (fun u : ℝ => post (Killed.drift L) R T N f (u.toNNReal,ω) i)
      (rawDrift L (post (Killed.drift L) R T N f (r.toNNReal,ω)) i) r := by
  let t := r.toNNReal
  let G := Killed.drift L
  let w := records L T N R ω
  let a := run G R (initial f) (prior t w)
  have ht : 0 < t := Real.toNNReal_pos.mpr hr
  have htr : (t : ℝ) = r := Real.coe_toNNReal _ hr.le
  have hw : Ordered w := ordered_book L T (positive N) (cap L R) ω
  have hb : mass L a.2 < R := prior_safe G R f hw ht hs
  have he : run G R (initial f) (through t w) = a :=
    no_arrival_memory G R f h ht hs (fun p hp he =>
      none p hp ((congrArg NNReal.toReal he).trans htr))
  have near : ∀ᶠ s in 𝓝 t, run G R (initial f) (through s w) = a := by
    rw [← nhdsLT_sup_nhdsGE,eventually_sup]
    constructor
    · filter_upwards [prior_eventually w t] with s hst
      rw [hst]
    · filter_upwards [through_right w t] with s hst
      rw [hst,he]
  have hval : ∀ᶠ u : ℝ in 𝓝 r, post G R T N f (u.toNNReal,ω) =
      Killed.move L (u - (a.1 : ℝ)).toNNReal a.2 := by
    filter_upwards [Ioi_mem_nhds hr,(continuous_real_toNNReal.tendsto r).eventually near]
      with u hu he'
    change value G R u.toNNReal (run G R (initial f) (through u.toNNReal w)) = _
    rw [he',value,ite_eq_left hb,evolve,NNReal.sub_def,Real.coe_toNNReal u (le_of_lt hu)] <;> rfl
  have ha : (a.1 : ℝ) < r := (NNReal.coe_lt_coe.mpr (prior_stamp G R f w ht)).trans_eq htr
  have hd := (Killed.derivative L a.2 i hi (r - (a.1 : ℝ)) (sub_pos.mpr ha)).comp_sub_const r (a.1 : ℝ)
  change HasDerivAt (fun u : ℝ => post G R T N f (u.toNNReal,ω) i)
    (rawDrift L (post G R T N f (r.toNNReal,ω)) i) r
  rw [hval.self_of_nhds]
  exact hd.congr_of_eventuallyEq (hval.mono fun _ h => congrFun h i)

theorem safe_coordinates (R : ℝ) (hf : Nonneg D f)
    (h : Good L T (positive N) ω)
    (hs : (T : WithTop ℝ≥0) < stop (Killed.drift L) R T N f ω) :
    Coordinates L T N (stop (Killed.drift L) R T N f)
      (post (Killed.drift L) R T N f) (pre (Killed.drift L) R T N f) ω where
  right := by
    intro t _ i _
    exact (continuous_apply i).continuousAt.comp_continuousWithinAt
      (state_right L R f (records L T N R ω) t)
  eqn := by
    intro r hr quiet i hi
    have ht : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2.le
    exact coordinate_derivative R f h hr.1 ((WithTop.coe_le_coe.mpr ht).trans hs.le) quiet i hi
  jump := by
    intro p hp i _
    exact congrFun (arrival_update (Killed.drift L) R hf h hp).2 i

end SHEUnified.R3
