import Unified.Theory07.MarkovList

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

variable {Q : Measure PathR} [IsProbabilityMeasure Q]

variable {u K q x : ℝ} {J i n : ℕ}

/-- Cut times clamped at the observation time. -/
def cut (J : ℕ) (u : ℝ) (i : ℕ) : ℝ≥0 := (min u (v J i)).toNNReal

def segment (J : ℕ) (u K q : ℝ) (i : ℕ) : Leg :=
  ⟨cut J u (i-1) - cut J u i,radius K q i⟩

/-- A cut exactly at u keeps a zero-duration test. Unreached stages contribute nothing. -/
def plan (J : ℕ) (u K q : ℝ) : ℕ → List Leg
  | 0 => []
  | i+1 => if v J (i+1) ≤ u then segment J u K q (i+1) :: plan J u K q i
           else plan J u K q i

def closedStage (J i : ℕ) (u : ℝ) : Set ℝ≥0 :=
  {t | v J i ≤ (t : ℝ) ∧ (t : ℝ) ≤ u ∧ (t : ℝ) ≤ v J (i-1)}

def allClosed (J : ℕ) (u K q x : ℝ) (w : PathR) (n : ℕ) :=
  ∀ i ∈ Finset.Icc 1 n, ∀ t ∈ closedStage J i u, |x + w t| < radius K q i

theorem v_anti (J : ℕ) : Antitone (v J) :=
  fun _ _ h => sub_le_sub (s_anti h) le_rfl

theorem cut_anti (J : ℕ) (u : ℝ) : Antitone (cut J u) :=
  fun _ _ h => Real.toNNReal_mono (min_le_min le_rfl (v_anti J h))

theorem cut_start (J : ℕ) (u : ℝ) : cut J u J = 0 := by
  unfold cut v
  rw [sub_self]
  exact Real.toNNReal_of_nonpos (min_le_right _ _)

theorem cut_miss (h : u < v J (i+1)) : cut J u (i+1) = cut J u i := by
  unfold cut
  rw [min_eq_left h.le,min_eq_left (h.le.trans (v_anti J (Nat.le_succ _)))]

theorem closed_eq (hi : i ≤ J) (hu : v J i ≤ u) :
    closedStage J i u = Icc (cut J u i) (cut J u (i-1)) := by
  have hv : 0 ≤ v J i := sub_nonneg.mpr (s_anti hi)
  have hm : 0 ≤ min u (v J (i-1)) :=
    le_min (hv.trans hu) (hv.trans (v_anti J (Nat.sub_le i 1)))
  ext t
  change (v J i ≤ (t : ℝ) ∧ (t : ℝ) ≤ u ∧ (t : ℝ) ≤ v J (i-1)) ↔
    ((cut J u i : ℝ) ≤ t ∧ (t : ℝ) ≤ cut J u (i-1))
  unfold cut
  rw [min_eq_right hu,Real.coe_toNNReal _ hv,Real.coe_toNNReal _ hm,le_min_iff]

theorem segment_end (J : ℕ) (u K q : ℝ) (i : ℕ) :
    cut J u i + (segment J u K q i).d = cut J u (i-1) :=
  add_tsub_cancel_of_le (cut_anti J u (Nat.sub_le i 1))

theorem future_add (a b : ℝ≥0) (w : PathR) :
    future b (future a w) = future (a+b) w := by
  ext t
  simp [future,add_assoc]

theorem shifted_alive (w : PathR) (a b : ℝ≥0) (hab : a ≤ b) (x r : ℝ) :
    alive ⟨b-a,r⟩ (x + w a) (future a w) ↔ ∀ t ∈ Icc a b, |x + w t| < r := by
  constructor
  · intro h t ht
    have hm := h (t-a) (tsub_le_tsub_right ht.2 a)
    simpa [future,add_tsub_cancel_of_le ht.1] using hm
  · intro h t ht
    have hm := h (a+t) ⟨self_le_add_right _ _, (add_le_add_right ht a).trans_eq (add_tsub_cancel_of_le hab)⟩
    simpa [future] using hm

theorem closed_succ (J : ℕ) (u K q x : ℝ) (w : PathR) (n : ℕ) :
    allClosed J u K q x w (n+1) ↔
    (∀ t ∈ closedStage J (n+1) u, |x + w t| < radius K q (n+1)) ∧
      allClosed J u K q x w n := by
  simp only [allClosed,Finset.mem_Icc]
  constructor
  · exact fun h => ⟨h _ (by omega),fun i hi => h i (by omega)⟩
  · rintro ⟨h1,h2⟩ i hi
    by_cases he : i = n+1
    · exact he.symm ▸ h1
    exact h2 i (by omega)

theorem plan_iff (hn : n ≤ J) (u K q x : ℝ) (w : PathR) :
    through (plan J u K q n) (x + w (cut J u n)) (future (cut J u n) w) ↔
      allClosed J u K q x w n := by
  induction n with
  | zero => simp [plan,through,allClosed]
  | succ n ih =>
    rw [closed_succ,plan]
    split
    next hu =>
      rw [through,closed_eq hn hu,future_add,segment_end]
      have e : x + w (cut J u (n+1)) + future (cut J u (n+1)) w (segment J u K q (n+1)).d =
          x + w (cut J u n) := by
        simp only [future,ContinuousMap.coe_mk,segment_end,Nat.succ_sub_one]
        ring
      rw [e,Nat.succ_sub_one,ih (by omega)]
      exact and_congr_left' (shifted_alive w _ _ (cut_anti J u (Nat.le_succ n)) _ _)
    next hu =>
      rw [cut_miss (lt_of_not_ge hu),ih (by omega)]
      have he : closedStage J (n+1) u = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ ht => hu (ht.1.trans ht.2.1)
      simp [he]

theorem plan_start (w : PathR) (hw : w 0 = 0) (J : ℕ) (u K q x : ℝ) :
    through (plan J u K q J) x w ↔ allClosed J u K q x w J := by
  have hf : future 0 w = w := by ext t; simp [future,hw]
  simpa only [cut_start,hw,add_zero,hf] using plan_iff (le_refl J) u K q x w

theorem plan_empty (hu : u < v J n) (K q : ℝ) : plan J u K q n = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [plan,ite_eq_right hu.not_ge]
    exact ih (hu.trans_le (v_anti J (Nat.le_succ n)))

theorem segment_duration (hi : i ≤ J) (hu : v J i ≤ u) (K q : ℝ) :
    ((segment J u K q i).d : ℝ) = min u (v J (i-1)) - v J i := by
  have hv : 0 ≤ v J i := sub_nonneg.mpr (s_anti hi)
  have hm : 0 ≤ min u (v J (i-1)) :=
    le_min (hv.trans hu) (hv.trans (v_anti J (Nat.sub_le i 1)))
  unfold segment
  rw [NNReal.coe_sub (cut_anti J u (Nat.sub_le i 1))]
  unfold cut
  rw [min_eq_right hu,Real.coe_toNNReal _ hv,Real.coe_toNNReal _ hm]

#print axioms v_anti
#print axioms cut_anti
#print axioms cut_start
#print axioms cut_miss
#print axioms closed_eq
#print axioms segment_end
#print axioms future_add
#print axioms shifted_alive
#print axioms closed_succ
#print axioms plan_iff
#print axioms plan_start
#print axioms plan_empty
#print axioms segment_duration
end Unified.Theory07.Killing
