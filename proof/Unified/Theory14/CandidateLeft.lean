import Unified.Theory14.CandidateConsistent

open MeasureTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Candidates

open Filter Topology

variable {D : Finset ℤ} {L : Model D} (G : Drift L) (R : ℝ)

variable {w : List Tag}

def prior (t : ℝ≥0) (w : List Tag) := w.filter fun p => decide (p.2.1 < t)

def left (f : Profile) (w : List Tag) (t : ℝ≥0) :=
  value G R t (run G R (initial f) (prior t w))

theorem through_split (t : ℝ≥0) (hw : Ordered w) :
    through t w = prior t w ∨ ∃ p ∈ w, p.2.1 = t ∧ through t w = prior t w ++ [p] := by
  induction w with
  | nil => exact Or.inl rfl
  | cons p w ih =>
    obtain ⟨hp,ho⟩ := List.pairwise_cons.mp hw
    by_cases h : p.2.1 < t
    · rcases ih ho with he | ⟨q,hq,eq,he⟩
      · left
        simpa only [through,prior,List.filter_cons,decide_eq_true_eq,ite_eq_left h,ite_eq_left h.le]
          using congrArg (p :: ·) he
      · right
        refine ⟨q,List.mem_cons_of_mem _ hq,eq,?_⟩
        simpa only [through,prior,List.filter_cons,decide_eq_true_eq,ite_eq_left h,ite_eq_left h.le,
          List.cons_append] using congrArg (p :: ·) he
    have hg (q : Tag) (hq : q ∈ w) : t < q.2.1 := (le_of_not_gt h).trans_lt (hp q hq)
    have ha : through t w = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q hq
      obtain ⟨hq,ht⟩ := List.mem_filter.mp hq
      exact (hg q hq).not_ge (of_decide_eq_true ht)
    have hb : prior t w = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q hq
      obtain ⟨hq,ht⟩ := List.mem_filter.mp hq
      exact (hg q hq).not_gt (of_decide_eq_true ht)
    by_cases he : p.2.1 = t
    · right
      refine ⟨p,List.mem_cons_self,he,?_⟩
      simp only [through,prior] at ha hb ⊢
      simp [ha,hb,h,he.le]
    · left
      have hn := (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he)).not_ge
      simp only [through,prior] at ha hb ⊢
      simp [ha,hb,h,hn]

theorem prior_eventually (w : List Tag) (t : ℝ≥0) :
    ∀ᶠ s in 𝓝[<] t, through s w = prior t w := by
  induction w with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons p w ih =>
    by_cases h : p.2.1 < t
    · filter_upwards [ih,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with s hs he
      have hp : p.2.1 ≤ s := (show p.2.1 < s from he).le
      simp only [through,prior] at hs ⊢
      simp [hs,h,hp]
    · filter_upwards [ih,self_mem_nhdsWithin] with s hs he
      have hp := ((show s < t from he).trans_le (le_of_not_gt h)).not_ge
      simp only [through,prior] at hs ⊢
      simp [hs,h,hp]

theorem left_limit (hc : ∀ x, Nonneg D x → Continuous (fun t => G.move t x))
    {f : Profile} (hf : Nonneg D f) (w : List Tag) (t : ℝ≥0) :
    Tendsto (state G R f w) (𝓝[<] t) (𝓝 (left G R f w t)) := by
  let a := run G R (initial f) (prior t w)
  have hp : Nonneg D a.2 := run_pos G R (a := initial f) hf _
  have hm : Continuous (fun s => value G R s a) := by
    by_cases h : mass L a.2 < R
    · simp only [value,h,ite_true,evolve]
      exact (hc _ hp).comp (continuous_id.sub continuous_const)
    · simp only [value,h,ite_false]
      exact continuous_const
  refine (hm.continuousWithinAt (x := t) (s := Iio t)).tendsto.congr' ?_
  filter_upwards [prior_eventually w t] with s hs
  rw [state,hs]

end Unified.Theory14.Candidates
