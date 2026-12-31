import Unified.Local16.AncestorRoute14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}

/-- The terminal payoff difference attached to a current edge, on its
actual future noise, normalized exactly by the original m. -/
def futureCharge (J : Set ℝ) (ζ m : ℝ) (B : ℕ → Set ℝ) (d R : ℕ → ℝ≥0)
    (kit : ∀ n, ShiftKit ρ f (d n)) (H : Ω → History) (N : Ω → E) (n j : ℕ) (w : Ω) : ℝ :=
  edgeWeight J ζ m (readPair f (rowEdge (historySeq B d kit H N n w) n j)
    (noiseSeq d kit N n w) (R n))

theorem futureCharge_meas (hf : Measurable f) {J : Set ℝ} (hJ : MeasurableSet J) (ζ m : ℝ)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n)) (d R : ℕ → ℝ≥0)
    (kit : ∀ n, ShiftKit ρ f (d n)) {H : Ω → History} (hH : Measurable H)
    {N : Ω → E} (hN : MeasurePreserving N P ρ) (n j : ℕ) :
    Measurable (futureCharge J ζ m B d R kit H N n j) :=
  (edgeWeight_meas hJ ζ m).comp ((readPair_meas hf (R n)).comp
    (((rowEdge_meas n j).comp (historySeq_meas hf B hB d kit hH hN n)).prodMk
      (noiseSeq_preserving d kit hN n).measurable))

/-- Exact same-future semigroup law for every random start in the current
history; the shift is the corresponding physical array, not a replacement. -/
theorem history_restart_node (hf : Measurable f) (B : ℕ → Set ℝ)
    (hB : ∀ n, MeasurableSet (B n)) (d : ℕ → ℝ≥0)
    (kit : ∀ n, ShiftKit ρ f (d n)) {H : Ω → History} (hH : Measurable H)
    {N : Ω → E} (hN : MeasurePreserving N P ρ) (hi : IndepFun H N P)
    (n j : ℕ) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      readState f (historySeq B d kit H N n w n j) (d n+t) (noiseSeq d kit N n w) =
      readState f (historySeq B d kit H N (n+1) w (n+1) (2*j)) t
        (noiseSeq d kit N (n+1) w) := by
  let v : History → FM := fun z => z n j
  have hv : Measurable v := (measurable_pi_apply j).comp (measurable_pi_apply n)
  have hU := historySeq_meas hf B hB d kit hH hN n
  have hZ := noiseSeq_preserving d kit hN n
  have hUZ := historySeq_indep hf B hB d kit hH hN hi n
  have hrest := random_reader_restart hf (hv.comp hU) hZ (hUZ.comp hv measurable_id)
    (d n) (kit n).g (kit n).preserving.measurable (kit n).restart
  filter_upwards [hrest] with w hw
  intro t
  rw [historySeq_even,noiseSeq]
  exact congrArg (fun p : Cad => p.val t) hw

/-- A split preserves the parent's terminal charge a.e. EXACTLY, after
actual repeated reader evaluation on the same future and restart. -/
theorem futureCharge_split (hf : Measurable f) (J : Set ℝ) (ζ m : ℝ)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n)) (d R : ℕ → ℝ≥0)
    (kit : ∀ n, ShiftKit ρ f (d n)) {H : Ω → History} (hH : Measurable H)
    {N : Ω → E} (hN : MeasurePreserving N P ρ) (hi : IndepFun H N P)
    (n j : ℕ) (hR : R n = d n + R (n+1)) :
    ∀ᵐ w ∂P, futureCharge J ζ m B d R kit H N (n+1) (2*j) w +
      futureCharge J ζ m B d R kit H N (n+1) (2*j+1) w =
      futureCharge J ζ m B d R kit H N n j w := by
  filter_upwards [history_restart_node hf B hB d kit hH hN hi n j,
    history_restart_node hf B hB d kit hH hN hi n (j+1)] with w h1 h2
  have e1 := h1 (R (n+1))
  have e2 := h2 (R (n+1))
  rw [← hR] at e1 e2
  unfold futureCharge rowEdge readPair
  change edgeWeight J ζ m
      (readState f (historySeq B d kit H N (n+1) w (n+1) (2*j))
        (R (n+1)) (noiseSeq d kit N (n+1) w),
       readState f (historySeq B d kit H N (n+1) w (n+1) (2*j+1))
        (R (n+1)) (noiseSeq d kit N (n+1) w)) +
    edgeWeight J ζ m
      (readState f (historySeq B d kit H N (n+1) w (n+1) (2*j+1))
        (R (n+1)) (noiseSeq d kit N (n+1) w),
       readState f (historySeq B d kit H N (n+1) w (n+1) (2*j+1+1))
        (R (n+1)) (noiseSeq d kit N (n+1) w)) =
    edgeWeight J ζ m (readState f (historySeq B d kit H N n w n j) (R n) (noiseSeq d kit N n w),
      readState f (historySeq B d kit H N n w n (j+1)) (R n) (noiseSeq d kit N n w))
  rw [show 2*j+1+1 = 2*(j+1) by omega,← e1,← e2]
  unfold edgeWeight
  ring

/-- Nonnegativity of each genuine edge charge at any remaining time. -/
theorem futureCharge_nonneg (hf : RepresentsFamily sol ρ K f) (J : Set ℝ)
    {ζ m : ℝ} (hζ : 0 < ζ) (hm : 0 < m)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n)) (d R : ℕ → ℝ≥0)
    (kit : ∀ n, ShiftKit ρ f (d n)) {H : Ω → History} (hH : Measurable H)
    {N : Ω → E} (hN : MeasurePreserving N P ρ) (hi : IndepFun H N P)
    (h0 : ∀ᵐ w ∂P, (H w 0 0).toMeasure ≤ (H w 0 1).toMeasure)
    (n j : ℕ) (hj : j < 2^n) :
    ∀ᵐ w ∂P, 0 ≤ futureCharge J ζ m B d R kit H N n j w := by
  have hU := historySeq_meas hf.measurable B hB d kit hH hN n
  have hZ := noiseSeq_preserving d kit hN n
  have hUZ := historySeq_indep hf.measurable B hB d kit hH hN hi n
  have ho : ∀ᵐ w ∂P, (rowEdge (historySeq B d kit H N n w) n j).1.toMeasure ≤
      (rowEdge (historySeq B d kit H N n w) n j).2.toMeasure :=
    (historySeq_order hf B hB d kit hH hN hi h0 n).mono fun w hw => hw j hj
  have hv := rowEdge_meas n j
  have h := reader_random_order hf (hv.comp hU) hZ (hUZ.comp hv measurable_id) ho
  filter_upwards [h] with w hw
  exact edgeWeight_nonneg J hζ hm _ (hw (R n))

def subtreeSum (c : ℕ → ℕ → Ω → ℝ) : ℕ → ℕ → ℕ → Ω → ℝ
  | 0,n,j => c n j
  | k+1,n,j => fun w => subtreeSum c k (n+1) (2*j) w +
                        subtreeSum c k (n+1) (2*j+1) w

/-- Exact numerical descendants of one binary prefix, with the original
dyadic finite index range, not a synthetic charge sum. -/
theorem subtreeSum_range (c : ℕ → ℕ → Ω → ℝ) (k n j : ℕ) (w : Ω) :
    subtreeSum c k n j w = ∑ l ∈ Finset.range (2^k), c (n+k) (j*2^k+l) w := by
  induction k generalizing n j with
  | zero => simp [subtreeSum]
  | succ k ih =>
    simp only [subtreeSum]; rw [ih,ih,pow_succ',show 2*2^k = 2^k+2^k by omega,Finset.sum_range_add]
    have e : n+1+k=n+(k+1) := by omega
    rw [e]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      congr 1
      ring
    · apply Finset.sum_congr rfl
      intro i hi
      congr 1
      ring

theorem subtreeSum_conserve (c : ℕ → ℕ → Ω → ℝ) (N : ℕ)
    (h : ∀ n < N, ∀ j, ∀ᵐ w ∂P, c (n+1) (2*j) w + c (n+1) (2*j+1) w = c n j w)
    (k n j : ℕ) (hn : n+k ≤ N) :
    ∀ᵐ w ∂P, subtreeSum c k n j w = c n j w := by
  induction k generalizing n j with
  | zero => exact ae_of_all _ fun _ => rfl
  | succ k ih =>
    filter_upwards [ih (n+1) (2*j) (by omega),ih (n+1) (2*j+1) (by omega),
      h n (by omega) j] with w h1 h2 h3
    simp only [subtreeSum]; rw [h1,h2,h3]

theorem futureCharge_descendants (hf : Measurable f) (J : Set ℝ) (ζ m : ℝ)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n)) (d R : ℕ → ℝ≥0)
    (kit : ∀ n, ShiftKit ρ f (d n)) {H : Ω → History} (hH : Measurable H)
    {N : Ω → E} (hN : MeasurePreserving N P ρ) (hi : IndepFun H N P)
    (M n j k : ℕ) (hR : ∀ n < M, R n = d n + R (n+1)) (hn : n+k ≤ M) :
    ∀ᵐ w ∂P, (∑ l ∈ Finset.range (2^k),
      futureCharge J ζ m B d R kit H N (n+k) (j*2^k+l) w) =
      futureCharge J ζ m B d R kit H N n j w := by
  have h := subtreeSum_conserve (P:=P) (futureCharge J ζ m B d R kit H N) M
    (fun n hn j => futureCharge_split hf J ζ m B hB d R kit hH hN hi n j (hR n hn)) k n j hn
  exact h.mono fun w hw => (subtreeSum_range _ k n j w).symm.trans hw

#print axioms futureCharge_meas
#print axioms history_restart_node
#print axioms futureCharge_split
#print axioms futureCharge_nonneg
#print axioms subtreeSum_range
#print axioms subtreeSum_conserve
#print axioms futureCharge_descendants
end Unified.Local16.Ancestor14
