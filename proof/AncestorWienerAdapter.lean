import AncestorWienerCost

open MeasureTheory ProbabilityTheory Set Filter
open Unified.Local16 Unified.Theory07.Killing
open scoped NNReal ENNReal
noncomputable section
namespace Unified.AncestorWiener
set_option maxHeartbeats 900000

open Exterior

variable {N n j : ℕ} {t : ℝ≥0} {x y L : ℝ} {w : PathR}

/-- The bit belonging to time s_i is the (N-i)-th low bit, counting from zero. -/
def flag (j k : ℕ) := (j / 2^k) % 2 != 0

theorem flag_step (j k : ℕ) : flag j (k+1) = flag (j/2) k := by
  unfold flag
  rw [Nat.div_div_eq_div_mul,pow_succ']

theorem history_flags (B : ℕ → Set ℝ) (u : ℕ → ℝ≥0) (n j : ℕ) (x : ℝ) (w : PathR) :
    w ∈ history u x (cells B n j) ↔
      ∀ i < n, (flag j (n-1-i) = true ↔ x + w (u i) ∉ B i) := by
  induction n generalizing j with
  | zero => simp [cells,history]
  | succ n ih =>
    rw [history_cons,ih]
    have bit : x + w (u n) ∈ childRegion (B n) (j%2 != 0) ↔
        (flag j 0 = true ↔ x + w (u n) ∉ B n) := by
      simp only [flag,pow_zero,Nat.div_one]
      cases (j%2 != 0) <;> simp [childRegion]
    rw [bit]
    constructor
    · rintro ⟨a,b⟩ i hi
      by_cases e : i = n
      · subst i
        simpa using b
      have h : i < n := by omega
      rw [show n.succ-1-i = n-1-i+1 by omega, flag_step]
      exact a i h
    intro a
    constructor
    · intro i hi
      have b := a i (by omega)
      rw [show n.succ-1-i = n-1-i+1 by omega, flag_step] at b
      exact b
    simpa using a n (Nat.lt_succ_self n)

theorem actual_iff (hn : 3 ≤ N) :
    w ∈ actual N t y L j x ↔
      |x + w t - y| < r N ∧ ∀ i ∈ Finset.Icc 3 N,
        (flag j (N-i) = true ↔ L * r i ≤ |x + w (t - (h i).toNNReal) - y|) := by
  unfold actual prescribed
  rw [mem_inter_iff,history_flags,mem_ofPred_eq,clock_end hn,target,
    Metric.mem_ball,Real.dist_eq,and_comm]
  apply and_congr_right
  intro _
  constructor
  · intro a i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
    have e := a (i-3) (by omega)
    rw [show N-2-1-(i-3) = N-i by omega, clock,grid,region,
      show i-3+3 = i by omega,ite_eq_left h₂, Metric.mem_ball, Real.dist_eq,not_lt] at e
    exact e
  intro a i hi
  rw [clock,grid,region,ite_eq_left (by omega),Metric.mem_ball, Real.dist_eq,not_lt,
    show N-2-1-i = N-(i+3) by omega]
  exact a (i+3) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

theorem outside_count (hn : 3 ≤ N) (j : ℕ) :
    ((Finset.Icc 3 N).filter (fun i => flag j (N-i))).card = outside (N-2) j := by
  suffices aux : ∀ n j : ℕ, ((Finset.Icc 3 (n+2)).filter
      (fun i => flag j (n+2-i))).card = outside n j by
    have a := aux (N-2) j
    rwa [show N-2+2 = N by omega] at a
  intro n j
  rw [Finset.card_filter]
  induction n generalizing j with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by decide : (2:ℕ) < 3),Finset.sum_empty,outside]
  | succ n ih =>
    rw [show n.succ+2 = (n+2)+1 by omega, Finset.sum_Icc_succ_top (by omega),
      outside, ← ih (j/2)]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have h := (Finset.mem_Icc.mp hi).2
      rw [show n+2+1-i = n+2-i+1 by omega,flag_step]
    simp [flag]

theorem routeTest_prefix {B C : ℕ → Set ℝ} {d e : ℕ → ℝ≥0}
    (hB : ∀ i < n, B i = C i) (hd : ∀ i < n, d i = e i)
    (j : ℕ) (q : ℝ → ℝ≥0∞) :
    routeTest B d n j q = routeTest C e n j q := by
  induction n generalizing j q with
  | zero => rfl
  | succ n ih =>
    rw [routeTest,routeTest,hB n (by omega),hd n (by omega)]
    exact ih (fun i hi => hB i (by omega)) (fun i hi => hd i (by omega)) _ _

/-- A direct adapter for an independently defined recursive test. Only its
values at the N−2 actual transitions are required. -/
theorem adapter (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hn : 3 ≤ N) (ht : h 3 ≤ (t:ℝ)) (y : ℝ) (hl : 1 < L)
    (R : ℕ → ℕ → (ℝ → ℝ≥0∞) → ℝ → ℝ≥0∞)
    (base : ∀ j q, R 0 j q = q)
    (step : ∀ i < N-2, ∀ j q, R (i+1) j q = R i (j/2)
      ((childRegion (region y L i) (j%2 != 0)).indicator (heatBorel (gap N t i:ℝ) q)))
    {J : Finset ℕ} (hj : ∀ j ∈ J, j < 2^(N-2))
    (hb : ∀ j ∈ J, (N:ℝ)/8 < (outside (N-2) j:ℝ)) :
    ∑ j ∈ J, (∫⁻ z, R (N-2) j ((Metric.ball y (r N)).indicator 1) z
      ∂diffuse ((t:ℝ)-h 3) μ) ≤
      ENNReal.ofReal (Real.exp (N - (1/2048:ℝ)*(L-1)^2*N)) * μ univ := by
  have eq (n) (h : n ≤ N-2) (j q) : R n j q = routeTest (region y L) (gap N t) n j q := by
    induction n generalizing j q with
    | zero => rw [base,routeTest]
    | succ n ih => rw [step n (by omega), ih (by omega),routeTest]
  have e : ((t - (h 3).toNNReal : ℝ≥0):ℝ) = (t:ℝ)-h 3 := by
    rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr ht),Real.coe_toNNReal _ (hp 3).le]
  rw [← e]
  simp only [eq (N-2) le_rfl]
  exact subfamily_le μ hn ht y hl hj hb

end Unified.AncestorWiener
