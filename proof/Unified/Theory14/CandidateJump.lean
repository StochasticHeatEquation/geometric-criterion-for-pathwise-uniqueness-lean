import Unified.Theory14.CandidateLeft

open MeasureTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Candidates

variable {D : Finset ℤ} {L : Model D} (G : Drift L) (R : ℝ)

variable {w : List Tag} {f : Profile}

/-- A difference between the two readings can occur only at the unique
candidate at t. Its entire mark is included, even at a mass overshoot. -/
theorem change_at (hf : Nonneg D f) (hw : Ordered w) {t : ℝ≥0}
    (hd : state G R f w t ≠ left G R f w t) :
    ∃ p ∈ w, p.2.1 = t ∧ accept L (left G R f w t) p ∧
      state G R f w t = addMark L (left G R f w t) p := by
  classical
  rcases through_split t hw with he | ⟨p,hp,rfl,he⟩
  · exact (hd (by rw [state,left,he])).elim
  let a := run G R (initial f) (prior p.2.1 w)
  have hj : state G R f w p.2.1 = value G R p.2.1 (step G R a p) := by
    rw [state,he,run,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl
  have hl : left G R f w p.2.1 = value G R p.2.1 a := rfl
  rw [hj,hl] at hd
  by_cases ha : mass L a.2 < R ∧ accept L (evolve G a p.2.1) p
  · have hv : value G R p.2.1 a = evolve G a p.2.1 := by rw [value,ite_eq_left ha.1]
    refine ⟨p,hp,rfl,by rw [hl,hv]; exact ha.2,?_⟩
    rw [hj,hl,hv]
    have hx : Nonneg D (step G R a p).2 :=
      step_pos G R (run_pos G R (a := initial f) hf _) p
    rw [step,ite_eq_left ha] at hx ⊢
    rw [value]
    split
    · simp only [evolve,tsub_self]
      exact G.zero _ hx
    · rfl
  · exact (hd (by rw [step,ite_eq_right ha])).elim

variable {Ω : Type} {T : ℝ≥0} {N : ℤ → Ω → Measure Raw} {ω : Ω}

def post (T : ℝ≥0) (N : ℤ → Ω → Measure Raw) (f : Profile) (z : ℝ≥0 × Ω) :=
  state G R f (records L T N R z.2) z.1

def pre (T : ℝ≥0) (N : ℤ → Ω → Measure Raw) (f : Profile) (z : ℝ≥0 × Ω) :=
  left G R f (records L T N R z.2) z.1

def stop (T : ℝ≥0) (N : ℤ → Ω → Measure Raw) (f : Profile) (ω : Ω) :=
  crossing G R f (records L T N R ω)

theorem actual_changes (hf : Nonneg D f) (h : Good L T (positive N) ω) :
    Dual.changes L N (stop G R T N f) (post G R T N f) (pre G R T N f) ω := by
  intro t hd
  by_cases ht : 0 < t ∧ (t : WithTop ℝ≥0) ≤ stop G R T N f ω
  · simp only [active,ite_eq_left ht] at hd ⊢
    obtain ⟨p,hp,he,ha,_⟩ := change_at G R hf
      (ordered_book L T (positive N) (cap L R) ω) (t := t) hd
    exact ⟨p.1,ha.1,p.2,he,((h.full_mem R p).mp hp).2.2.2.2,ha.2.2⟩
  · exact (hd (by simp only [active,ite_eq_right ht])).elim

end Unified.Theory14.Candidates
