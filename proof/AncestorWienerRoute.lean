import AncestorWienerList

open MeasureTheory ProbabilityTheory Set Filter
open Unified.Local16 Unified.Theory07.Killing
open scoped NNReal ENNReal
noncomputable section
namespace Unified.AncestorWiener
set_option maxHeartbeats 900000

/-- L01 reads the least significant bit at the last observation. -/
def childRegion (C : Set ℝ) (b : Bool) : Set ℝ := if b then Cᶜ else C

def routeTest (B : ℕ → Set ℝ) (d : ℕ → ℝ≥0) : ℕ → ℕ → (ℝ → ℝ≥0∞) → ℝ → ℝ≥0∞
  | 0, _, q => q
  | n+1, j, q => routeTest B d n (j/2)
      ((childRegion (B n) (j%2 != 0)).indicator (heatBorel (d n:ℝ) q))

def cells (B : ℕ → Set ℝ) : ℕ → ℕ → List (Set ℝ)
  | 0, _ => []
  | n+1, j => childRegion (B n) (j%2 != 0) :: cells B n (j/2)

variable {B : ℕ → Set ℝ} {u d : ℕ → ℝ≥0} {A : Set ℝ} {x : ℝ}

@[simp] theorem cells_length (n j : ℕ) : (cells B n j).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp only [cells, List.length_cons, ih]

theorem cells_meas (hb : ∀ i, MeasurableSet (B i)) (n j : ℕ) :
    BorelList (cells B n j) := by
  induction n generalizing j with
  | zero => simp [BorelList,cells]
  | succ n ih =>
    intro C hc
    rw [cells, List.mem_cons] at hc
    rcases hc with rfl | hc
    · unfold childRegion
      split
      · exact (hb n).compl
      · exact hb n
    exact ih _ C hc

theorem backward_cells (n j : ℕ) (q : ℝ → ℝ≥0∞) :
    backward d (cells B n j) q = routeTest B d n j q := by
  induction n generalizing j q with
  | zero => rfl
  | succ n ih => rw [cells, backward, cells_length, ih, routeTest]

/-- Rewrite an independently defined L01 recursion without importing it. -/
theorem routeTest_unique (R : ℕ → ℕ → (ℝ → ℝ≥0∞) → ℝ → ℝ≥0∞)
    (base : ∀ j q, R 0 j q = q)
    (step : ∀ n j q, R (n+1) j q = R n (j/2)
      ((childRegion (B n) (j%2 != 0)).indicator (heatBorel (d n:ℝ) q))) :
    R = routeTest B d := by
  funext n j q
  induction n generalizing j q with
  | zero => rw [base,routeTest]
  | succ n ih => rw [step,ih,routeTest]

def prescribed (B : ℕ → Set ℝ) (u : ℕ → ℝ≥0) (A : Set ℝ) (n j : ℕ) (x : ℝ) :
    Set PathR := history u x (cells B n j) ∩ {w | x + w (u n) ∈ A}

theorem prescribed_meas (hb : ∀ i, MeasurableSet (B i)) (ha : MeasurableSet A) (n j : ℕ) :
    MeasurableSet (prescribed B u A n j x) :=
  (history_meas (cells_meas hb n j)).inter
    (ha.preimage (measurable_const.add (ContinuousMap.measurable_eval (u n))))

theorem test_meas (hb : ∀ i, MeasurableSet (B i)) (ha : MeasurableSet A) (n j : ℕ) :
    Measurable (routeTest B d n j (A.indicator 1)) := by
  rw [← backward_cells]
  exact backward_meas (cells_meas hb n j) (measurable_const.indicator ha)

theorem heat_prescribed (hd : ∀ i, u i + d i = u (i+1))
    (hb : ∀ i, MeasurableSet (B i)) (ha : MeasurableSet A) (n j : ℕ) (x : ℝ) :
    heatBorel (u 0) (routeTest B d n j (A.indicator 1)) x =
      Wiener (prescribed B u A n j x) := by
  simpa only [prescribed,backward_cells,cells_length] using
    heat_history x hd (cells_meas hb n j) ha

theorem diffuse_prescribed (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hd : ∀ i, u i + d i = u (i+1))
    (hb : ∀ i, MeasurableSet (B i)) (ha : MeasurableSet A) (n j : ℕ) :
    (∫⁻ z, routeTest B d n j (A.indicator 1) z ∂diffuse (u 0) μ) =
      ∫⁻ x, Wiener (prescribed B u A n j x) ∂μ := by
  simpa only [prescribed,backward_cells,cells_length] using
    diffuse_history μ hd (cells_meas hb n j) ha

theorem history_cons {n j : ℕ} {w : PathR} :
    w ∈ history u x (cells B (n+1) j) ↔
      w ∈ history u x (cells B n (j/2)) ∧
      x + w (u n) ∈ childRegion (B n) (j%2 != 0) := by
  simp only [cells,history,mem_inter_iff,mem_ofPred_eq,cells_length]

theorem label_unique {w : PathR} {n j k : ℕ} (hj : j < 2^n) (hk : k < 2^n)
    (h₁ : w ∈ history u x (cells B n j))
    (h₂ : w ∈ history u x (cells B n k)) : j = k := by
  induction n generalizing j k with
  | zero => simp only [pow_zero] at hj hk; omega
  | succ n ih =>
    rw [pow_succ] at hj hk
    obtain ⟨a,b⟩ := history_cons.mp h₁
    obtain ⟨c,e⟩ := history_cons.mp h₂
    have eq := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hj)
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hk) a c
    by_cases h : j%2 = k%2
    · omega
    by_cases hj' : j%2 = 0
    · have hk' : k%2 = 1 := by omega
      simp [childRegion,hj',hk'] at b e
      exact (e b).elim
    have hj'' : j%2 = 1 := by omega
    have hk' : k%2 = 0 := by omega
    simp [childRegion,hj'',hk'] at b e
    exact (b e).elim

theorem disjoint_labels {n : ℕ} {s : Finset ℕ}
    (h : ∀ j ∈ s, j < 2^n) :
    (s : Set ℕ).PairwiseDisjoint (fun j => prescribed B u A n j x) := by
  intro j hj k hk hne
  apply Set.disjoint_left.mpr
  intro w hw hv
  exact hne (label_unique (h j hj) (h k hk) hw.1 hv.1)

end Unified.AncestorWiener
