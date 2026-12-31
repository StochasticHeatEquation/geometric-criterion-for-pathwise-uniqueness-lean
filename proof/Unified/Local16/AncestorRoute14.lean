import Unified.Local16.AncestorTreeOrder14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}

def childRegion (B : Set ℝ) (outside : Bool) : Set ℝ := if outside then Bᶜ else B
def childIndex (j : ℕ) (outside : Bool) : ℕ := if outside then 2*j+1 else 2*j
def splitEdge (B : Set ℝ) (p : FM × FM) (outside : Bool) : FM × FM :=
  if outside then (middle B p,p.2) else (p.1,middle B p)

theorem childRegion_meas {B : Set ℝ} (hB : MeasurableSet B) (outside : Bool) :
    MeasurableSet (childRegion B outside) := by
  cases outside <;> simp [childRegion,hB,hB.compl]

theorem splitEdge_meas {B : Set ℝ} (hB : MeasurableSet B) (outside : Bool) :
    Measurable (fun p => splitEdge B p outside) := by
  cases outside
  · simp only [splitEdge,Bool.false_eq_true,if_false]
    exact measurable_fst.prodMk (middle_meas hB)
  · simp only [splitEdge,if_true]
    exact (middle_meas hB).prodMk measurable_snd

theorem splitEdge_order (B : Set ℝ) (p : FM × FM)
    (ho : p.1.toMeasure ≤ p.2.toMeasure) (outside : Bool) :
    (splitEdge B p outside).1.toMeasure ≤ (splitEdge B p outside).2.toMeasure := by
  cases outside
  · exact (middle_order B p ho).1
  · exact (middle_order B p ho).2

theorem splitEdge_gap {B : Set ℝ} (hB : MeasurableSet B) (p : FM × FM)
    (ho : p.1.toMeasure ≤ p.2.toMeasure) (outside : Bool) :
    gap (splitEdge B p outside) = (gap p).restrict (childRegion B outside) := by
  cases outside
  · exact gap_middle_inside B p ho
  · exact middle_complement hB p ho

theorem history_child_edge (B : ℕ → Set ℝ) (d : ℕ → ℝ≥0) (kit : ∀ n, ShiftKit ρ f (d n))
    (H : Ω → History) (N : Ω → E) (n j : ℕ) (outside : Bool) (w : Ω) :
    rowEdge (historySeq B d kit H N (n+1) w) (n+1) (childIndex j outside) =
      readPair f (splitEdge (B n) (rowEdge (historySeq B d kit H N n w) n j) outside)
        (noiseSeq d kit N n w) (d n) := by
  cases outside
  · simp only [childIndex,Bool.false_eq_true,if_false,rowEdge,splitEdge,
      historySeq_even,historySeq_odd,readPair,readState]
  · simp only [childIndex,if_true,rowEdge,splitEdge,historySeq_odd,
      show 2*j+1+1 = 2*(j+1) by omega,historySeq_even,readPair,readState]

/-- Exact actual one-step Brownian route transition. Restriction is
BEFORE the same-driver evolution, just as in the original proof. -/
theorem history_child_mean (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (d : ℕ → ℝ≥0) (hd : ∀ n, 0 < d n) (kit : ∀ n, ShiftKit ρ f (d n))
    {H : Ω → History} (hH : Measurable H) {N : Ω → E} (hN : MeasurePreserving N P ρ)
    (hi : IndepFun H N P) (h0 : ∀ᵐ w ∂P, (H w 0 0).toMeasure ≤ (H w 0 1).toMeasure)
    (n j : ℕ) (hj : j < 2^n) (outside : Bool) {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ w, ∫⁻ x, q x ∂(gap (rowEdge (historySeq B d kit H N (n+1) w) (n+1)
      (childIndex j outside))).toMeasure ∂P) =
    ∫⁻ w, ∫⁻ x, (childRegion (B n) outside).indicator (heatBorel (d n : ℝ) q) x
      ∂(gap (rowEdge (historySeq B d kit H N n w) n j)).toMeasure ∂P := by
  let U := historySeq B d kit H N n
  let Z := noiseSeq d kit N n
  let v : History → FM × FM := fun X => splitEdge (B n) (rowEdge X n j) outside
  have hU := historySeq_meas hf.measurable B hB d kit hH hN n
  have hZ := noiseSeq_preserving d kit hN n
  have hUZ := historySeq_indep hf.measurable B hB d kit hH hN hi n
  have hvo : ∀ᵐ w ∂P, (rowEdge (U w) n j).1.toMeasure ≤ (rowEdge (U w) n j).2.toMeasure :=
    (historySeq_order hf B hB d kit hH hN hi h0 n).mono fun w hw => hw j hj
  have hv : Measurable v := (splitEdge_meas (hB n) outside).comp (rowEdge_meas n j)
  have hv' : ∀ᵐ w ∂P, (v (U w)).1.toMeasure ≤ (v (U w)).2.toMeasure :=
    hvo.mono fun w hw => splitEdge_order _ _ hw outside
  simp_rw [history_child_edge B d kit H N n j outside]
  change (∫⁻ w, ∫⁻ x, q x ∂(gap (readPair f (v (U w)) (Z w) (d n))).toMeasure ∂P) = _
  refine (random_gap_heat_lintegral hf hh (hv.comp hU) hZ
    (hUZ.comp hv measurable_id) hv' (d n) (hd n) hq).trans ?_
  apply lintegral_congr_ae
  filter_upwards [hvo] with w hw
  change (∫⁻ x, heatBorel (d n : ℝ) q x ∂(gap (splitEdge (B n) (rowEdge (U w) n j) outside)).toMeasure) = _
  rw [splitEdge_gap (hB n) _ hw outside]
  exact (lintegral_indicator (childRegion_meas (hB n) outside) _).symm

/-- Brownian route test, composed backwards through exactly the prescribed
inside/outside restrictions and heat kernels. -/
def routeTest (B : ℕ → Set ℝ) (d : ℕ → ℝ≥0) : ℕ → ℕ → (ℝ → ℝ≥0∞) → (ℝ → ℝ≥0∞)
  | 0, _, q => q
  | n+1, j, q => routeTest B d n (j/2)
      ((childRegion (B n) (j%2 != 0)).indicator (heatBorel (d n : ℝ) q))

theorem routeTest_meas (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (d : ℕ → ℝ≥0) (n j : ℕ) {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    Measurable (routeTest B d n j q) := by
  induction n generalizing j q with
  | zero => exact hq
  | succ n ih =>
    exact ih (j/2) ((heatBorel_meas _ hq).indicator (childRegion_meas (hB n) _))

theorem childIndex_div (j : ℕ) : childIndex (j/2) (j%2 != 0) = j := by
  by_cases h : j%2 = 0
  · have e : (j%2 != 0) = false := by simp [h]
    rw [e]
    simp only [childIndex,Bool.false_eq_true,if_false]
    omega
  · have h1 : j%2=1 := by omega
    have e : (j%2 != 0) = true := by simp [h1]
    rw [e]
    simp only [childIndex,if_true]
    omega

/-- The terminal expected gap of each genuine label is exactly its
prescribed Brownian route test against the actual initial gap. -/
theorem history_route_mean (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (d : ℕ → ℝ≥0) (hd : ∀ n, 0 < d n) (kit : ∀ n, ShiftKit ρ f (d n))
    {H : Ω → History} (hH : Measurable H) {N : Ω → E} (hN : MeasurePreserving N P ρ)
    (hi : IndepFun H N P) (h0 : ∀ᵐ w ∂P, (H w 0 0).toMeasure ≤ (H w 0 1).toMeasure)
    (n j : ℕ) (hj : j < 2^n) {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ w, ∫⁻ x, q x ∂(gap (rowEdge (historySeq B d kit H N n w) n j)).toMeasure ∂P) =
      ∫⁻ w, ∫⁻ x, routeTest B d n j q x ∂(gap (rowEdge (H w) 0 0)).toMeasure ∂P := by
  induction n generalizing j q with
  | zero =>
    have e : j=0 := by omega
    subst j
    rfl
  | succ n ih =>
    have hj' : j/2 < 2^n := by rw [pow_succ] at hj; omega
    have he := history_child_mean hf hh B hB d hd kit hH hN hi h0 n (j/2) hj'
      (j%2 != 0) hq
    rw [childIndex_div] at he
    rw [he,routeTest]
    exact ih (j/2) hj' ((heatBorel_meas _ hq).indicator (childRegion_meas (hB n) _))

#print axioms splitEdge_gap
#print axioms history_child_edge
#print axioms history_child_mean
#print axioms routeTest_meas
#print axioms history_route_mean
end Unified.Local16.Ancestor14
