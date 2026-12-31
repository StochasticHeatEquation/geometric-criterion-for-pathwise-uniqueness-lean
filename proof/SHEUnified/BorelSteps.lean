import SHEUnified.WindowCorrelation

open MeasureTheory Set Unified.Theory14
open scoped NNReal

noncomputable section
namespace SHEUnified
variable {M : Type} [MeasurableSpace M] [StandardBorelSpace M]
    {d : ℕ} {v : ℝ} (S : Scheme d (ℝ × M)) (f : State d)
    (F : ℝ → ℝ → State d →o State d)

/-- For measurability one can refresh the clock even on rejected marks.
The map of an entire step is enough, including when an accepted mark
has a zero increment and is indistinguishable from rejection in the state. -/
def refresh (a : ℝ × State d) (p : ℝ × M) : ℝ × State d :=
  (p.1,S.step p (F a.1 p.1 a.2))

def runAll (w : List (ℝ × M)) (t : ℝ) : State d :=
  let a := w.foldl (refresh S F) (0,f)
  F a.1 t a.2

theorem runAll_last (w : List (ℝ × M)) (p : ℝ × M) (t : ℝ) :
    runAll S f F (w ++ [p]) t = F p.1 t (S.step p (runAll S f F w p.1)) := by
  simp only [runAll,List.foldl_append,List.foldl_cons,List.foldl_nil,refresh]

theorem runAll_eq_observe (flow : FlowOn v F) {w : List (ℝ × M)} {t : ℝ}
    (ht : 0 ≤ t) (htv : t ≤ v) (hw : timeOrdered w)
    (timed : ∀ p ∈ w, p.1 ∈ Ioc 0 t) :
    runAll S f F w t = observe S f F w t := by
  classical
  induction w using List.reverseRecOn generalizing t with
  | nil => rfl
  | append_singleton w p ih =>
    obtain ⟨ord,_,cross⟩ := List.pairwise_append.mp hw
    obtain ⟨hp,hpt⟩ := timed p (by simp)
    have first : ∀ q ∈ w, q.1 ∈ Ioc 0 p.1 := fun q hq =>
      ⟨(timed q (List.mem_append_left _ hq)).1,(cross q hq p (by simp)).le⟩
    have stamp := replay_stamp S f F w hp.le (fun q hq => ⟨(first q hq).1.le,(first q hq).2⟩)
    rw [runAll_last,ih hp.le (hpt.trans htv) ord first]
    unfold observe
    rw [replay_last,probe,Scheme.step]
    dsimp only
    split
    · rfl
    · exact flow.restart _ p.1 t stamp.1 stamp.2 hpt htv _

theorem runAll_measurable
    (mf : Measurable fun z : ℝ × ℝ × State d => F z.1 z.2.1 z.2.2)
    (ms : Measurable fun z : (ℝ × M) × State d => S.step z.1 z.2)
    (n : ℕ) (t : ℝ) :
    Measurable fun u : Fin n → ℝ × M => runAll S f F (List.ofFn u) t := by
  have mr : Measurable fun z : (ℝ × State d) × (ℝ × M) => refresh S F z.1 z.2 := by
    have pre : Measurable fun z : (ℝ × State d) × (ℝ × M) => F z.1.1 z.2.1 z.1.2 :=
      mf.comp (measurable_fst.fst.prodMk (measurable_snd.fst.prodMk measurable_fst.snd))
    exact measurable_snd.fst.prodMk (ms.comp (measurable_snd.prodMk pre))
  have fold (k : ℕ) : Measurable fun z : (ℝ × State d) × (Fin k → ℝ × M) =>
      (List.ofFn z.2).foldl (refresh S F) z.1 := by
    induction k with
    | zero =>
      simp only [List.ofFn_zero,List.foldl_nil]
      exact measurable_fst
    | succ k ih =>
      simp only [List.ofFn_succ,List.foldl_cons]
      have head : Measurable fun z : (ℝ × State d) × (Fin (k+1) → ℝ × M) =>
          refresh S F z.1 (z.2 0) :=
        mr.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
      have tail : Measurable fun z : (ℝ × State d) × (Fin (k+1) → ℝ × M) =>
          fun i : Fin k => z.2 i.succ :=
        measurable_pi_iff.mpr (fun i => (measurable_pi_apply i.succ).comp measurable_snd)
      exact ih.comp (head.prodMk tail)
  have mem : Measurable fun u : Fin n → ℝ × M =>
      (List.ofFn u).foldl (refresh S F) (0,f) :=
    (fold n).comp (measurable_const.prodMk measurable_id)
  exact mf.comp (mem.fst.prodMk (measurable_const.prodMk mem.snd))

/-- Separate measurability of the acceptance decision is unnecessary.
A jointly Borel flow and the Borel combined one-step update (identity
on rejection) imply the precise finite-list calculation used above. -/
theorem construction_of_borel_steps (flow : FlowOn v F) (hv : 0 < v)
    (mf : Measurable fun z : ℝ × ℝ × State d => F z.1 z.2.1 z.2.2)
    (ms : Measurable fun z : (ℝ × M) × State d => S.step z.1 z.2) :
    MeasurableConstruction S f F v := by
  classical
  intro n
  let G : Set (Fin n → ℝ × M) :=
    {u | timeOrdered (List.ofFn u) ∧ ∀ p ∈ List.ofFn u, p.1 ∈ Ioc 0 v}
  have eq : G = {u | timeOrdered (List.ofFn u)} ∩
      ⋂ i : Fin n, {u | (u i).1 ∈ Ioc 0 v} := by
    ext u
    simp [G,List.mem_ofFn]
  have mg : MeasurableSet G := by
    rw [eq]
    exact (timeOrdered_measurable n).inter
      (MeasurableSet.iInter fun i => (measurable_pi_apply i).fst measurableSet_Ioc)
  have rep : (fun u : Fin n → ℝ × M => finiteTerminal S f F v (List.ofFn u)) =
      fun u => if u ∈ G then runAll S f F (List.ofFn u) v else f := by
    funext u
    by_cases h : u ∈ G
    · rw [if_pos h,finiteTerminal]
      change timeOrdered (List.ofFn u) ∧ ∀ p ∈ List.ofFn u, p.1 ∈ Ioc 0 v at h
      rw [if_pos h]
      exact (runAll_eq_observe S f F flow hv.le le_rfl h.1 h.2).symm
    · rw [if_neg h,finiteTerminal]
      change ¬ (timeOrdered (List.ofFn u) ∧ ∀ p ∈ List.ofFn u, p.1 ∈ Ioc 0 v) at h
      rw [if_neg h]
  rw [rep]
  exact Measurable.ite mg (runAll_measurable S f F mf ms n v) measurable_const

end SHEUnified
