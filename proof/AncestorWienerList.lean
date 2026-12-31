import AncestorWienerStep

open MeasureTheory ProbabilityTheory Set Filter
open Unified.Local16 Unified.Theory07.Killing
open scoped NNReal ENNReal
noncomputable section
namespace Unified.AncestorWiener
set_option maxHeartbeats 900000

/- The latest check is at the head of the list. Each transition uses the
time gap following that check. The last endpoint is left as a free test. -/
def history (u : ℕ → ℝ≥0) (x : ℝ) : List (Set ℝ) → Set PathR
  | [] => univ
  | C :: l => history u x l ∩ {w | x + w (u l.length) ∈ C}

def backward (d : ℕ → ℝ≥0) : List (Set ℝ) → (ℝ → ℝ≥0∞) → ℝ → ℝ≥0∞
  | [], q => q
  | C :: l, q => backward d l (C.indicator (heatBorel (d l.length:ℝ) q))

def BorelList (l : List (Set ℝ)) := ∀ C ∈ l, MeasurableSet C

variable {u d : ℕ → ℝ≥0} {q : ℝ → ℝ≥0∞} {l : List (Set ℝ)} {x : ℝ}

theorem BorelList.tail {C : Set ℝ} (h : BorelList (C :: l)) : BorelList l :=
  fun A ha => h A (List.mem_cons_of_mem _ ha)

theorem BorelList.head {C : Set ℝ} (h : BorelList (C :: l)) : MeasurableSet C :=
  h C List.mem_cons_self

theorem history_meas (h : BorelList l) : MeasurableSet (history u x l) := by
  induction l with
  | nil => exact MeasurableSet.univ
  | cons C l ih =>
    exact (ih h.tail).inter (h.head.preimage
      (measurable_const.add (ContinuousMap.measurable_eval (u l.length))))

theorem backward_meas (h : BorelList l) (hq : Measurable q) :
    Measurable (backward d l q) := by
  induction l generalizing q with
  | nil => exact hq
  | cons C l ih =>
    exact ih h.tail ((heatBorel_meas (d l.length) hq).indicator h.head)

theorem history_stop (hu : Monotone u) (T : ℝ≥0)
    (ht : ∀ i < l.length, u i ≤ T) (w : PathR) :
    past T w ∈ history u x l ↔ w ∈ history u x l := by
  induction l with
  | nil => rfl
  | cons C l ih =>
    have h := ht l.length (Nat.lt_succ_self _)
    have hi := ih (fun i hi => (hu hi.le).trans h)
    simp only [history, mem_inter_iff, mem_ofPred_eq, hi]
    change _ ∧ x + w (min (u l.length) T) ∈ C ↔ _
    rw [min_eq_left h]

/-- Arbitrary finite Borel route, actual Wiener law, arbitrary terminal test. -/
theorem history_integral (hd : ∀ i, u i + d i = u (i+1))
    (h : BorelList l) (hq : Measurable q) (x : ℝ) :
    heatBorel (u 0:ℝ) (backward d l q) x =
      ∫⁻ w, (history u x l).indicator (fun w => q (x + w (u l.length))) w ∂Wiener := by
  have hu : Monotone u := monotone_nat_of_le_succ fun i => by
    rw [← hd i]
    exact le_add_of_nonneg_right (by exact zero_le : (0 : ℝ≥0) ≤ d i)
  induction l generalizing q with
  | nil => simpa [backward,history] using endpoint (u 0) x hq
  | cons C l ih =>
    rw [backward, ih h.tail ((heatBorel_meas _ hq).indicator h.head)]
    have hs := split_heat (u l.length) (d l.length) x
      (history_meas (u:=u) (x:=x) h)
      (history_stop hu _ (fun i hi => hu (Nat.le_of_lt_succ hi))) hq
    rw [hd l.length] at hs
    refine Eq.trans ?_ hs
    apply lintegral_congr
    intro w
    by_cases hw : w ∈ history u x l <;> by_cases hc : x + w (u l.length) ∈ C <;>
      simp [history,hw,hc]

theorem heat_history (x : ℝ)
    (hd : ∀ i, u i + d i = u (i+1)) (h : BorelList l)
    {A : Set ℝ} (ha : MeasurableSet A) :
    heatBorel (u 0) (backward d l (A.indicator 1)) x =
      Wiener (history u x l ∩ {w | x + w (u l.length) ∈ A}) := by
  have hq : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator ha
  refine (history_integral hd h hq x).trans ?_
  have he := (history_meas (u:=u) (x:=x) h).inter
    (ha.preimage (measurable_const (a:=x) |>.add (ContinuousMap.measurable_eval (u l.length))))
  refine Eq.trans ?_ (lintegral_indicator_one (μ:=Wiener) he)
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ history u x l <;> by_cases ha' : x + w (u l.length) ∈ A <;>
    simp [hw,ha']

theorem diffuse_history (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hd : ∀ i, u i + d i = u (i+1)) (h : BorelList l)
    {A : Set ℝ} (ha : MeasurableSet A) :
    (∫⁻ z, backward d l (A.indicator 1) z ∂diffuse (u 0) μ) =
      ∫⁻ x, Wiener (history u x l ∩ {w | x + w (u l.length) ∈ A}) ∂μ := by
  have hq : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator ha
  rw [diffuse_lintegral _ _ (backward_meas h hq)]
  apply lintegral_congr
  exact fun x => heat_history x hd h ha

end Unified.AncestorWiener
