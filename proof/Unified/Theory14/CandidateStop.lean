import Unified.Theory14.CandidateSource
import Unified.Theory14.CandidateStep

open MeasureTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Candidates

variable {D : Finset ℤ} {L : Model D} (G : Drift L) (R : ℝ)

variable {a : Memory} {p : Tag} {w : List Tag}

theorem step_pos (h : Nonneg D a.2) (p : Tag) : Nonneg D (step G R a p).2 := by
  classical
  rw [step]
  split
  · next ha =>
      intro i hi
      apply add_nonneg (G.pos _ _ h i hi)
      split
      · exact div_nonneg (L.hε.le.trans ha.2.2.1) L.hl.le
      · exact le_rfl
  · exact h

theorem run_pos (h : Nonneg D a.2) (w : List Tag) : Nonneg D (run G R a w).2 := by
  induction w generalizing a with
  | nil => exact h
  | cons p w ih => exact ih (step_pos G R h p)

theorem frozen (h : R ≤ mass L a.2) (w : List Tag) : run G R a w = a := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change run G R (step G R a p) w = _
    simpa [step,h.not_gt] using ih

theorem holds (h : Nonneg D a.2) (t : ℝ≥0) :
    Nonneg D (value G R t a) ∧
      (R ≤ mass L (value G R t a) ↔ R ≤ mass L a.2) := by
  rw [value]
  split
  · next hm =>
      exact ⟨G.pos _ _ h,iff_of_false ((G.contract _ _ h).trans_lt hm).not_ge hm.not_ge⟩
  · exact ⟨h,Iff.rfl⟩

theorem stamp_bound {t : ℝ≥0} (h : a.1 ≤ t) (hw : ∀ q ∈ w, stamp q ≤ t) :
    (run G R a w).1 ≤ t := by
  induction w generalizing a with
  | nil => exact h
  | cons p w ih =>
    change (run G R (step G R a p) w).1 ≤ t
    apply ih _ (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    rw [step]
    split
    · exact hw p List.mem_cons_self
    · exact h

theorem later_alarm {t : ℝ≥0} (h : mass L a.2 < R ∨ t < a.1)
    (hw : ∀ q ∈ w, t < stamp q) : (t : WithTop ℝ≥0) < alarm L R (run G R a w) := by
  induction w generalizing a with
  | nil =>
    change (t : WithTop ℝ≥0) < alarm L R a
    rw [alarm]
    split
    · exact WithTop.coe_lt_top _
    · next hn => exact WithTop.coe_lt_coe.mpr (h.resolve_left hn)
  | cons p w ih =>
    change (t : WithTop ℝ≥0) < alarm L R (run G R (step G R a p) w)
    apply ih _ (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    rw [step]
    split
    · exact Or.inr (hw p List.mem_cons_self)
    · exact h

def initial (f : Profile) : Memory := (0,f)

def state (f : Profile) (w : List Tag) (t : ℝ≥0) :=
  value G R t (run G R (initial f) (through t w))

def crossing (f : Profile) (w : List Tag) := alarm L R (run G R (initial f) w)

theorem crossing_le (f : Profile) (hw : Ordered w) (t : ℝ≥0) :
    crossing G R f w ≤ (t : WithTop ℝ≥0) ↔
      R ≤ mass L (run G R (initial f) (through t w)).2 := by
  obtain ⟨u,hu,ht⟩ := split_at hw t
  have he : run G R (initial f) w = run G R (run G R (initial f) (through t w)) u :=
    (congrArg (run G R (initial f)) hu).trans (by simp only [run,List.foldl_append])
  rw [crossing,he]
  by_cases h : R ≤ mass L (run G R (initial f) (through t w)).2
  · rw [frozen G R h,alarm,ite_eq_right h.not_gt]
    exact iff_of_true (WithTop.coe_le_coe.mpr (stamp_bound G R (t := t)
      (a := initial f) (zero_le) (fun _ hq => of_decide_eq_true (List.mem_filter.mp hq).2))) h
  · exact iff_of_false (later_alarm G R (Or.inl (lt_of_not_ge h)) ht).not_ge h

theorem first_hit {f : Profile} (hf : Nonneg D f) (hw : Ordered w) (t : ℝ≥0) :
    crossing G R f w ≤ (t : WithTop ℝ≥0) ↔ R ≤ mass L (state G R f w t) :=
  (crossing_le G R f hw t).trans
    (holds G R (run_pos G R (a := initial f) hf (through t w)) t).2.symm

variable {Ω : Type} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {W : Ω → List Tag}

theorem adapted (h : History F W) (f : Profile) (t : ℝ≥0) :
    Measurable[F t] (fun ω => state G R f (W ω) t) :=
  (value_meas G R t).comp ((run_meas G R (initial f)).comp (h.past t))

theorem crossing_stop (h : History F W) (f : Profile) :
    IsStoppingTime F (fun ω => crossing G R f (W ω)) := by
  intro t
  simp only [crossing_le G R f (h.sorted _)]
  exact measurableSet_le measurable_const
    ((mass_meas L).comp (((run_meas G R (initial f)).comp (h.past t)).snd))

end Unified.Theory14.Candidates
