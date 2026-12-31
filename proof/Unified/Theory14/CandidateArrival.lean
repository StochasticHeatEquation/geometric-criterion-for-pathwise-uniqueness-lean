import Unified.Theory14.CandidateBook

open MeasureTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Candidates


variable {w : List Tag} {n : ℕ} {t : ℝ≥0}

theorem split_at (h : Ordered w) (t : ℝ≥0) :
    ∃ r, w = through t w ++ r ∧ ∀ p ∈ r, t < stamp p := by
  induction w with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons p w ih =>
    obtain ⟨hp,hw⟩ := List.pairwise_cons.mp h
    by_cases ht : p.2.1 ≤ t
    · obtain ⟨r,hr,hg⟩ := ih hw
      refine ⟨r,?_,hg⟩
      simpa only [through,List.filter_cons,decide_eq_true_eq,ite_eq_left ht,List.cons_append,
        List.cons.injEq,true_and] using congrArg (p :: ·) hr
    · have he : ∀ q ∈ p :: w, t < stamp q := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact lt_of_not_ge ht
        · exact (lt_of_not_ge ht).trans (hp q hq)
      refine ⟨p :: w,?_,he⟩
      have hem : through t (p :: w) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro q hq
        obtain ⟨hq,hs⟩ := List.mem_filter.mp hq
        exact (he q hq).not_ge (of_decide_eq_true hs)
      rw [hem,List.nil_append]

theorem is_prefix (h : Ordered w) (t : ℝ≥0) : List.IsPrefix (through t w) w := by
  obtain ⟨r,hr,_⟩ := split_at h t
  exact ⟨r,hr.symm⟩

def arrival (n : ℕ) (w : List Tag) : WithTop ℝ≥0 :=
  if n < w.length then ↑(stamp (nth n w)) else ⊤

theorem nth_prefix (h : Ordered w) (hn : n < (through t w).length) :
    nth n (through t w) = nth n w := by
  have hp := is_prefix h t
  simp only [nth,List.getElem?_eq_getElem hn,
    List.getElem?_eq_getElem (hn.trans_le hp.length_le),Option.getD_some,hp.getElem hn]

theorem arrival_le (h : Ordered w) :
    arrival n w ≤ (t : WithTop ℝ≥0) ↔ n < (through t w).length := by
  constructor
  · intro ha
    by_cases hn : n < w.length
    · rw [arrival,ite_eq_left hn,WithTop.coe_le_coe] at ha
      by_contra hb
      obtain ⟨r,hr,hg⟩ := split_at h t
      have hp : nth n w ∈ r := by
        simp only [nth,List.getElem?_eq_getElem hn,Option.getD_some]
        have he (v : List Tag) (hv : w = v ++ r) (hnv : v.length ≤ n) : w[n] ∈ r := by
          subst w
          rw [List.getElem_append_right hnv]
          exact List.getElem_mem _
        exact he _ hr (le_of_not_gt hb)
      exact (hg _ hp).not_ge ha
    · rw [arrival,ite_eq_right hn] at ha
      exact ((WithTop.coe_lt_top t).not_ge ha).elim
  · intro hn
    have hn' := hn.trans_le (is_prefix h t).length_le
    rw [arrival,ite_eq_left hn',WithTop.coe_le_coe,← nth_prefix h hn]
    have hp : nth n (through t w) ∈ through t w := by
      simp only [nth,List.getElem?_eq_getElem hn,Option.getD_some]
      exact List.getElem_mem _
    exact of_decide_eq_true (List.mem_filter.mp hp).2

variable {Ω : Type} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {W : Ω → List Tag}

theorem History.meas (h : History F W) : Measurable W :=
  h.total.mono (iSup_le fun t => F.le t) le_rfl

theorem History.stop (h : History F W) (n : ℕ) :
    IsStoppingTime F (fun ω => arrival n (W ω)) := by
  intro t
  simp only [arrival_le (h.sorted _)]
  exact measurableSet_lt measurable_const (length_meas.comp (h.past t))

/-- The mark is padded by zero only when there is no nth arrival.
The stopping time itself takes value infinity there. -/
theorem History.at_arrival (h : History F W) (n : ℕ) :
    Measurable[(h.stop n).measurableSpace] (fun ω => nth n (W ω)) := by
  intro A ha
  refine ⟨((nth_meas n).comp h.total) ha,?_⟩
  intro t
  have eq : (fun ω => nth n (W ω)) ⁻¹' A ∩ {ω | arrival n (W ω) ≤ (t : WithTop ℝ≥0)} =
      (fun ω => nth n (through t (W ω))) ⁻¹' A ∩ {ω | arrival n (W ω) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,arrival_le (h.sorted ω)]
    by_cases hn : n < (through t (W ω)).length
    · rw [nth_prefix (h.sorted ω) hn]
    · simp [hn]
  rw [eq]
  exact (((nth_meas n).comp (h.past t)) ha).inter (h.stop n t)

theorem History.label (h : History F W) (n : ℕ) :
    Measurable[(h.stop n).measurableSpace] (fun ω => (nth n (W ω)).1) :=
  (h.at_arrival n).fst

theorem History.marks (h : History F W) (n : ℕ) :
    Measurable[(h.stop n).measurableSpace] (fun ω => (nth n (W ω)).2.2) :=
  (h.at_arrival n).snd.snd

end Unified.Theory14.Candidates
