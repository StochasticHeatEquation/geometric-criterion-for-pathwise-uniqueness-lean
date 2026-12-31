import Unified.Local16.AncestorShift14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

abbrev Row := ℕ → FM
abbrev History := ℕ → Row

/-- Even nodes are old nodes, odd nodes the true inserted pair midpoint:
lower state plus the restricted positive gap. -/
def insertNode (B : Set ℝ) (u : Row) (j : ℕ) : FM :=
  if j % 2 = 0 then u (j/2) else middle B (u (j/2),u (j/2+1))

theorem insert_even (B : Set ℝ) (u : Row) (j : ℕ) :
    insertNode B u (2*j) = u j := by simp [insertNode]

theorem insert_odd (B : Set ℝ) (u : Row) (j : ℕ) :
    insertNode B u (2*j+1) = middle B (u j,u (j+1)) := by
  have hd : (2*j+1)/2 = j := by omega
  have hm : ¬ (2*j+1)%2 = 0 := by omega
  simp [insertNode,hd,hm]

theorem insertNode_meas {B : Set ℝ} (hB : MeasurableSet B) (j : ℕ) :
    Measurable (fun u : Row => insertNode B u j) := by
  by_cases hj : j%2 = 0
  · simpa [insertNode,hj] using (measurable_pi_apply (j/2) :
      Measurable (fun u : Row => u (j/2)))
  · simp only [insertNode,if_neg hj]
    exact (middle_meas hB).comp
      ((measurable_pi_apply (j/2) : Measurable (fun u : Row => u (j/2))).prodMk
        (measurable_pi_apply (j/2+1)))

def setRow (H : History) (k : ℕ) (u : Row) : History :=
  fun i => if i=k then u else H i

theorem setRow_meas (k : ℕ) : Measurable (fun z : History × Row => setRow z.1 k z.2) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i=k
  · simpa [setRow,hi] using (measurable_snd : Measurable (Prod.snd : History × Row → Row))
  · simp only [setRow,if_neg hi]
    exact (measurable_pi_apply i : Measurable (fun H : History => H i)).comp measurable_fst

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {f : Reader E}

def readRow (f : Reader E) (B : Set ℝ) (n : ℕ) (d : ℝ≥0) (z : History × E) : Row :=
  fun j => readState f (insertNode B (z.1 n) j) d z.2

theorem readRow_meas (hf : Measurable f) {B : Set ℝ} (hB : MeasurableSet B)
    (n : ℕ) (d : ℝ≥0) : Measurable (readRow f B n d) := by
  apply measurable_pi_iff.mpr
  intro j
  have h : Measurable (fun z : History × E => insertNode B (z.1 n) j) :=
    (insertNode_meas hB j).comp ((measurable_pi_apply n).comp measurable_fst)
  exact ((measurable_pi_apply d).comp measurable_subtypeVal).comp
    (hf.comp (h.prodMk measurable_snd))

/-- Same-array future noise at each cut, recursively shifted rather than
independently sampled. -/
def noiseSeq (d : ℕ → ℝ≥0) (kit : ∀ n, ShiftKit ρ f (d n))
    (N : Ω → E) : ℕ → Ω → E
  | 0 => N
  | n+1 => (kit n).g ∘ noiseSeq d kit N n

theorem noiseSeq_preserving (d : ℕ → ℝ≥0) (kit : ∀ n, ShiftKit ρ f (d n))
    {N : Ω → E} (hN : MeasurePreserving N P ρ) (n : ℕ) :
    MeasurePreserving (noiseSeq d kit N n) P ρ := by
  induction n with
  | zero => exact hN
  | succ n ih => exact (kit n).preserving.comp ih

/-- All previous label states are retained; odd node j is inserted from
its adjacent parents at the current cut, then every node evolves on the
same noise array, and only the new row is appended. -/
def historySeq (B : ℕ → Set ℝ) (d : ℕ → ℝ≥0) (kit : ∀ n, ShiftKit ρ f (d n))
    (H : Ω → History) (N : Ω → E) : ℕ → Ω → History
  | 0 => H
  | n+1 => fun w => setRow (historySeq B d kit H N n w) (n+1)
    (readRow f (B n) n (d n) (historySeq B d kit H N n w,noiseSeq d kit N n w))

theorem historySeq_meas (hf : Measurable f) (B : ℕ → Set ℝ)
    (hB : ∀ n, MeasurableSet (B n)) (d : ℕ → ℝ≥0) (kit : ∀ n, ShiftKit ρ f (d n))
    {H : Ω → History} (hH : Measurable H) {N : Ω → E} (hN : MeasurePreserving N P ρ)
    (n : ℕ) : Measurable (historySeq B d kit H N n) := by
  induction n with
  | zero => exact hH
  | succ n ih =>
    exact (setRow_meas (n+1)).comp
      (ih.prodMk ((readRow_meas hf (hB n) n (d n)).comp
        (ih.prodMk (noiseSeq_preserving d kit hN n).measurable)))

theorem historySeq_indep (hf : Measurable f) (B : ℕ → Set ℝ)
    (hB : ∀ n, MeasurableSet (B n)) (d : ℕ → ℝ≥0) (kit : ∀ n, ShiftKit ρ f (d n))
    {H : Ω → History} (hH : Measurable H) {N : Ω → E} (hN : MeasurePreserving N P ρ)
    (hi : IndepFun H N P) (n : ℕ) :
    IndepFun (historySeq B d kit H N n) (noiseSeq d kit N n) P := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    have hhist := historySeq_meas hf B hB d kit hH hN n
    have hnoise := noiseSeq_preserving d kit hN n
    have h := history_indep hhist hnoise ih
      (readRow f (B n) n (d n)) (readRow_meas hf (hB n) n (d n))
      (kit n).g (kit n).preserving.measurable
      (fun H => (kit n).tuple (fun j => insertNode (B n) (H n) j))
    exact h.comp (setRow_meas (n+1)) measurable_id

/-- Grid-row persistence: past states are not reread or overwritten. -/
theorem historySeq_past (B : ℕ → Set ℝ) (d : ℕ → ℝ≥0) (kit : ∀ n, ShiftKit ρ f (d n))
    (H : Ω → History) (N : Ω → E) (n i : ℕ) (hi : i ≤ n) (w : Ω) :
    historySeq B d kit H N (n+1) w i = historySeq B d kit H N n w i := by
  simp [historySeq,setRow,show i ≠ n+1 by omega]

theorem historySeq_even (B : ℕ → Set ℝ) (d : ℕ → ℝ≥0) (kit : ∀ n, ShiftKit ρ f (d n))
    (H : Ω → History) (N : Ω → E) (n j : ℕ) (w : Ω) :
    historySeq B d kit H N (n+1) w (n+1) (2*j) =
      readState f (historySeq B d kit H N n w n j) (d n) (noiseSeq d kit N n w) := by
  simp [historySeq,setRow,readRow,insert_even]

theorem historySeq_odd (B : ℕ → Set ℝ) (d : ℕ → ℝ≥0) (kit : ∀ n, ShiftKit ρ f (d n))
    (H : Ω → History) (N : Ω → E) (n j : ℕ) (w : Ω) :
    historySeq B d kit H N (n+1) w (n+1) (2*j+1) =
      readState f (middle (B n)
        (historySeq B d kit H N n w n j,historySeq B d kit H N n w n (j+1)))
        (d n) (noiseSeq d kit N n w) := by
  simp [historySeq,setRow,readRow,insert_odd]

#print axioms insertNode_meas
#print axioms readRow_meas
#print axioms noiseSeq_preserving
#print axioms historySeq_meas
#print axioms historySeq_indep
#print axioms historySeq_past
#print axioms historySeq_even
#print axioms historySeq_odd
end Unified.Local16.Ancestor14
