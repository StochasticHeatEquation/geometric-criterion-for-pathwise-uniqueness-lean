import SHEUnified.R2.RestartList
import Unified.MildShift

/-! The original table on its translated clock. Missing entries stay at infinity.
No sorting, deletion of equal times or selection of a representative index. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory11.Restart43.FiniteTable
open Unified Unified.Theory10 SHEUnified.R2
set_option maxHeartbeats 1200000
local notation "Time" => WithTop ℝ≥0
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {n j : ℕ} {T l h s : ℝ≥0} {P : Measure Ω}

/-- This is definitionally the filtration of both actual shifted noises. -/
abbrev clock (F : Filtration ℝ≥0 m) (l : ℝ≥0) :=
  Shift.filtration (τ := fun _ => l) (isStoppingTime_const F l)

theorem clock_at (F : Filtration ℝ≥0 m) (l s : ℝ≥0) :
    clock F l s = F (l+s) :=
  Shift.const F l s

theorem start_known {ξ : Ω → FM} (hx : Measurable[F l] ξ) :
    Measurable[clock F l 0] ξ := by
  rwa [clock_at,add_zero]

def tick (l h : ℝ≥0) (r : Time) : Time :=
  if (l : Time) < r ∧ r ≤ ((l+h : ℝ≥0) : Time)
  then ((r.untopA-l : ℝ≥0) : Time) else ⊤

theorem untop (s : ℝ≥0) : (s : Time).untopA = s :=
  WithTop.untopA_eq_untop (show (s : Time) ≠ ⊤ from WithTop.coe_ne_top)

theorem coe_of_le {r : Time} (hr : r ≤ (s : Time)) :
    (r.untopA : Time) = r := by
  rw [WithTop.untopA_eq_untop (hr.trans_lt (WithTop.coe_lt_top _)).ne,WithTop.coe_untop]

theorem slots (l h : ℝ≥0) (r : Time) :
    (r ≤ (l : Time) ∧ tick l h r = ⊤) ∨
    (∃ t : ℝ≥0, 0 < t ∧ t ≤ h ∧ ((l+t : ℝ≥0) : Time) = r ∧ tick l h r = (t : Time)) ∨
    (((l+h : ℝ≥0) : Time) < r ∧ tick l h r = ⊤) := by
  rcases le_or_gt r (l : Time) with he|ha
  · exact Or.inl ⟨he,ite_eq_right (fun h => he.not_gt h.1)⟩
  rcases le_or_gt r ((l+h : ℝ≥0) : Time) with hb|hc
  · have eq := coe_of_le hb
    have lt : l < r.untopA := WithTop.coe_lt_coe.mp (ha.trans_eq eq.symm)
    have le : r.untopA ≤ l+h := WithTop.coe_le_coe.mp (eq.le.trans hb)
    refine Or.inr (Or.inl ⟨r.untopA-l,tsub_pos_iff_lt.mpr lt,?_,?_,ite_eq_left ⟨ha,hb⟩⟩)
    · exact tsub_le_iff_right.mpr (by rwa [add_comm])
    rw [add_tsub_cancel_of_le lt.le,eq]
  exact Or.inr (Or.inr ⟨hc,ite_eq_right (fun h => hc.not_ge h.2)⟩)

theorem tick_le (l h s : ℝ≥0) (r : Time) :
    tick l h r ≤ (s : Time) ↔
      r ≤ ((l + min h s : ℝ≥0) : Time) ∧ ¬ r ≤ (l : Time) := by
  rcases slots l h r with ⟨he,e⟩|⟨t,ht,th,eq,e⟩|⟨hl,e⟩
  · rw [e]
    exact ⟨fun u => False.elim ((WithTop.coe_lt_top s).not_ge u),
      fun u => False.elim (u.2 he)⟩
  · rw [e,← eq]
    have hn : ¬ l + t ≤ l := (lt_add_of_pos_right l ht).not_ge
    simp only [WithTop.coe_le_coe,add_le_add_iff_left,le_min_iff,th,true_and,hn,not_false_eq_true,and_true]
  have hn : ¬ r ≤ ((l + min h s : ℝ≥0) : Time) :=
    fun hr => hl.not_ge (hr.trans (WithTop.coe_le_coe.mpr (add_le_add_right (min_le_left _ _) _)))
  rw [e]
  exact ⟨fun u => False.elim ((WithTop.coe_lt_top s).not_ge u),
    fun u => False.elim (hn u.1)⟩

theorem tick_eq (l h t : ℝ≥0) (r : Time) :
    (t : Time) = tick l h r ↔ 0 < t ∧ t ≤ h ∧ ((l+t : ℝ≥0) : Time) = r := by
  rcases slots l h r with ⟨he,e⟩|⟨u,hu,uh,eq,e⟩|⟨hl,e⟩
  · rw [e]
    exact ⟨fun h => (WithTop.coe_ne_top h).elim,fun h => False.elim
      ((WithTop.coe_lt_coe.mpr (lt_add_of_pos_right l h.1)).not_ge (h.2.2.le.trans he))⟩
  · rw [e,← eq]
    constructor
    · intro ht
      have et : t = u := WithTop.coe_injective ht
      subst t
      exact ⟨hu,uh,rfl⟩
    intro ht
    have et : l + t = l + u := WithTop.coe_injective ht.2.2
    exact congrArg (fun z : ℝ≥0 => (z : Time)) (add_left_cancel et)
  rw [e]
  exact ⟨fun h => (WithTop.coe_ne_top h).elim,fun h => False.elim
    (hl.not_ge (h.2.2.ge.trans (WithTop.coe_le_coe.mpr (add_le_add_right h.2.1 l))))⟩

omit m in
theorem tick_event (l h s : ℝ≥0) (τ : Ω → Time) :
    {ω | tick l h (τ ω) ≤ (s : Time)} =
      {ω | τ ω ≤ ((l + min h s : ℝ≥0) : Time)} ∩ {ω | τ ω ≤ (l : Time)}ᶜ := by
  ext ω
  exact tick_le l h s (τ ω)

theorem tick_stop (l h : ℝ≥0) {τ : Ω → Time} (ht : IsStoppingTime F τ) :
    IsStoppingTime (clock F l) (fun ω => tick l h (τ ω)) := by
  intro s
  change MeasurableSet[clock F l s] {ω | tick l h (τ ω) ≤ (s : Time)}
  rw [clock_at,tick_event]
  exact (F.mono (add_le_add_right (min_le_right h s) l) _ (ht _)).inter
    (F.mono (show l ≤ l+s from le_self_add) _ (ht l)).compl

/-- On the visible part of a mark, intersect the old stopped event
with the complement of the closed past. This works also for τ = ∞. -/
theorem stopped_le (l h : ℝ≥0) {τ : Ω → Time} (ht : IsStoppingTime F τ) :
    ht.measurableSpace ≤ (tick_stop l h ht).measurableSpace := by
  intro A hA
  obtain ⟨ha,hb⟩ := (ht.measurableSet A).mp hA
  refine ((tick_stop l h ht).measurableSet A).mpr ⟨?_,fun s => ?_⟩
  · have hle : (⨆ t, F t) ≤ ⨆ t, clock F l t :=
      iSup_mono (Shift.le_filtration (τ := fun _ => l) (isStoppingTime_const F l))
    exact hle _ ha
  rw [clock_at,tick_event,← inter_assoc]
  exact (F.mono (add_le_add_right (min_le_right h s) l) _ (hb _)).inter
    (F.mono (show l ≤ l+s from le_self_add) _ (ht l)).compl

def window (l h : ℝ≥0) (I : Inserts F n) : Inserts (clock F l) n where
  time i ω := tick l h (I.time i ω)
  stop i := tick_stop l h (I.stop i)
  mass := I.mass
  known i := (I.known i).mono (stopped_le l h (I.stop i)) le_rfl

theorem batch (l h t : ℝ≥0) (I : Inserts F n) (ω : Ω) :
    impulseAt (window l h I) ω (t : Time) =
      if 0 < t ∧ t ≤ h then impulseAt I ω ((l+t : ℝ≥0) : Time) else 0 := by
  classical
  by_cases ht : 0 < t ∧ t ≤ h
  · rw [ite_eq_left ht]
    unfold impulseAt
    apply Finset.sum_congr rfl
    intro i _
    simp only [window,tick_eq,ht.1,ht.2,true_and]
  rw [ite_eq_right ht]
  unfold impulseAt
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right fun e => ht ⟨((tick_eq l h t (I.time i ω)).mp e).1,
    ((tick_eq l h t (I.time i ω)).mp e).2.1⟩

theorem ordered (ht : l+h ≤ T) {I : Inserts F n} {J : Inserts F j}
    (ho : OrderedImpulses P T I J) :
    OrderedImpulses P h (window l h I) (window l h J) := by
  apply (ordered_impulses_iff _ _ _).mpr
  filter_upwards [(ordered_impulses_iff _ _ _).mp ho] with ω hw r hr
  have he := coe_of_le hr
  have le : r.untopA ≤ h := WithTop.coe_le_coe.mp (he.le.trans hr)
  rw [← he,batch,batch]
  split
  · exact hw _ (WithTop.coe_le_coe.mpr ((add_le_add_right le l).trans ht))
  exact le_rfl

theorem supported {I : Inserts F n} {A : Set ℝ}
    (ha : ∀ᵐ ω ∂P, ∀ i, (l : Time) < I.time i ω → I.time i ω ≤ ((l+h : ℝ≥0) : Time) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ A) :
    ∀ᵐ ω ∂P, ∀ i, (window l h I).time i ω ≤ (h : Time) →
      ∀ᵐ x ∂((window l h I).mass i ω).toMeasure, x ∈ A := by
  filter_upwards [ha] with ω hw i hi
  obtain ⟨le,gt⟩ := (tick_le l h h (I.time i ω)).mp hi
  exact hw i (lt_of_not_ge gt) (by simpa only [min_self] using le)

/-- All joint coordinates are kept, so a pathwise batch law can be
specialized to any random time without a union of exceptional events. -/
theorem simultaneous (l h : ℝ≥0) (I : Inserts F n) (ω : Ω) :
    ∀ t : ℝ≥0, t ≤ h →
      impulseAt (window l h I) ω (t : Time) =
        if 0 < t then impulseAt I ω ((l+t : ℝ≥0) : Time) else 0 := by
  intro t ht
  simpa only [ht,and_true] using batch l h t I ω

end Unified.Theory11.Restart43.FiniteTable
