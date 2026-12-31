import Unified.Theory14.CandidateStop

open MeasureTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Candidates

variable {D : Finset ℤ} {L : Model D} (G : Drift L) (R : ℝ)

variable {a : Memory} {w : List Tag} {S : ℝ}

theorem accept_bound (ha : Nonneg D a.2) (hr : mass L a.2 < R) {p : Tag}
    (h : accept L (evolve G a p.2.1) p) : p.2.2.2 ≤ cap L R :=
  h.2.2.2.trans (rate_bound L (G.pos _ _ ha)
    ((G.contract _ _ ha).trans hr.le) _ h.1)

theorem safe_before (h : mass L (run G R a w).2 < R) : mass L a.2 < R := by
  by_contra! hh
  rw [frozen G R hh] at h
  exact h.not_ge hh

/-- Extra candidates with marks above the smaller cap cannot fire until
the smaller mass level has been reached. No semigroup identity is needed:
the memory is updated only on acceptance. -/
theorem safe_run (hs : R ≤ S) (ha : Nonneg D a.2)
    (h : mass L (run G R a (lower (cap L R) w)).2 < R) :
    run G S a w = run G R a (lower (cap L R) w) := by
  classical
  induction w generalizing a with
  | nil => rfl
  | cons p w ih =>
    have hr := safe_before G R h
    have ht := hr.trans_le hs
    by_cases hp : p.2.2.2 ≤ cap L R
    · have he : step G S a p = step G R a p := by simp [step,hr,ht]
      simp only [lower,List.filter_cons,decide_eq_true_eq,ite_eq_left hp,run,List.foldl_cons,he] at h ⊢
      exact ih (step_pos G R ha p) h
    · have hn : ¬ accept L (evolve G a p.2.1) p := fun g => hp (accept_bound G R ha hr g)
      have he : step G S a p = a := by simp [step,hn]
      simp only [lower,List.filter_cons,decide_eq_true_eq,ite_eq_right hp,run,List.foldl_cons,he] at h ⊢
      exact ih ha h

theorem lower_through (b : ℝ) (t : ℝ≥0) (w : List Tag) :
    through t (lower b w) = lower b (through t w) := by
  simp only [through,lower,List.filter_filter,Bool.and_comm]

theorem consistent (hs : R ≤ S) {f : Profile} (hf : Nonneg D f) (hw : Ordered w)
    {t : ℝ≥0} (h : (t : WithTop ℝ≥0) < crossing G R f (lower (cap L R) w)) :
    state G S f w t = state G R f (lower (cap L R) w) t := by
  have ho : Ordered (lower (cap L R) w) := List.Pairwise.filter _ hw
  have hr := lt_of_not_ge (mt (crossing_le G R f ho t).mpr h.not_ge)
  rw [lower_through] at hr
  rw [state,state,lower_through,safe_run G R hs (a := initial f) hf hr,
    value,ite_eq_left (hr.trans_le hs),value,ite_eq_left hr]

/-- The crossing atom is included at its own time and future candidates
can never overwrite the overshoot. -/
theorem crossing_atom {f : Profile} {p : Tag} {v : List Tag} (hw : Ordered w)
    (he : through p.2.1 w = v ++ [p])
    (ha : mass L (run G R (initial f) v).2 < R)
    (hp : accept L (evolve G (run G R (initial f) v) p.2.1) p)
    (hh : R ≤ mass L (addMark L (evolve G (run G R (initial f) v) p.2.1) p)) :
    crossing G R f w = ↑p.2.1 ∧
    state G R f w p.2.1 = addMark L (evolve G (run G R (initial f) v) p.2.1) p := by
  let x := addMark L (evolve G (run G R (initial f) v) p.2.1) p
  have hj : run G R (initial f) (through p.2.1 w) = (p.2.1,x) := by
    rw [he,run,List.foldl_append,List.foldl_cons,List.foldl_nil,step,ite_eq_left ⟨ha,hp⟩]
    rfl
  obtain ⟨u,hu,_⟩ := split_at hw p.2.1
  have hu' : run G R (initial f) w = (p.2.1,x) := by
    calc
      _ = run G R (run G R (initial f) (through p.2.1 w)) u :=
        (congrArg (run G R (initial f)) hu).trans (by simp only [run,List.foldl_append])
      _ = _ := by rw [hj]; exact frozen G R (a := (p.2.1,x)) hh u
  rw [crossing,hu',state,hj,alarm,ite_eq_right hh.not_gt,value,ite_eq_right hh.not_gt]
  exact ⟨rfl,rfl⟩

end Unified.Theory14.Candidates
