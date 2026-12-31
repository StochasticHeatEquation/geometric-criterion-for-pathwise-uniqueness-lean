import Unified.L15Boundary.PairRepair

/-! Extract the constants and absolute-time inequalities needed in the
detection application. No grid-moment or far-pair bound is an input. -/

open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace SHEUnified.PairFive.Repair
universe u w

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a β K A B D c C h : ℝ}

/-- D is the packing constant, A the upper exit mass coefficient, and
B the multiplier of the exit mass in the conditional probability bound. -/
def cap (D A B : ℝ) := max 1 (max D (max A (B*A)))

theorem cap_bounds (D A B : ℝ) :
    0 < cap D A B ∧ D ≤ cap D A B ∧ A ≤ cap D A B ∧ B*A ≤ cap D A B := by
  have h₀ : max D (max A (B*A)) ≤ cap D A B := le_max_right ..
  have h₁ : max A (B*A) ≤ cap D A B := (le_max_right ..).trans h₀
  exact ⟨zero_lt_one.trans_le (le_max_left ..),(le_max_left ..).trans h₀,
    (le_max_left ..).trans h₁,(le_max_right ..).trans h₁⟩

/-- Output data at one of the two restarts, extended by zero off the cut.
The window starts at elapsed time s-h, and the success event will be
constructed in elapsed time. The explicit upper constants need not coincide. -/
structure Trial (P : Measure Ω) (F : Filtration ℝ≥0 m) (q H a K A h : ℝ) where
  t : ℝ≥0
  x : ℝ
  tx : (5:ℝ)/4 ≤ t ∧ (t:ℝ) ≤ 3/2 ∧ |x| ≤ 1
  J : ℝ≥0 → Set ℝ
  step : ∀ r ∈ Icc t 2, ∃ s : ℝ, 0 < s ∧ s - h ≤ (r:ℝ)-t ∧
    J r = {y | |y-x| < K * s^(1/q)}
  w : Ω → ℝ
  wm : Measurable[F (t - h.toNNReal)] w
  wb : ∀ᵐ z ∂P, 0 ≤ w z ∧ w z ≤ h^a
  cut : Set Ω
  mc : MeasurableSet[F t] cut
  M : ℝ≥0 → Ω → ℝ
  mart : Martingale (fun u : Icc t (2:ℝ≥0) => M u.val) (interval F t 2) P
  mn : ∀ u ∈ Icc t 2, 0 ≤ᵐ[P] M u
  exitBound : ∀ᵐ z ∂P, M t z ≤ A * h^a
  mass : ℝ≥0 → Ω → ℝ
  dom : ∀ u ∈ Icc t 2, mass u ≤ᵐ[P] M u
  X : ℝ≥0 → ℝ≥0 → Ω → ℝ
  xm : ∀ v ∈ Icc t 2, ∀ u ∈ Icc t v, Measurable[F u] (X v u)
  xn : ∀ v ∈ Icc t 2, ∀ᵐ z ∂P, ∀ u ∈ Icc t v, 0 ≤ X v u z
  loc : ∀ v ∈ Icc t 2, LocalOn P F t v (X v)
  endpoint : ∀ v ∈ Icc t 2, X v v =ᵐ[P] mass v
  bound : ∀ v ∈ Icc t 2, ∀ u ∈ Icc t v, X v u ≤ᵐ[P] mass u

variable (d : Trial P F q H a K A h)

/-- For T=2 the duration is in the exact range of success-transfer. -/
theorem Trial.duration : (2:ℝ) - d.t ∈ Icc (1/2:ℝ) (3/4) :=
  ⟨by linarith [d.tx.2.1],by linarith [d.tx.1]⟩

theorem Trial.before_end (hh : h ≤ 1/8) : (2:ℝ) - d.t < 1-h := by
  linarith [d.duration.2]

theorem Trial.time : d.t ≤ 2 := by
  change (d.t : ℝ) ≤ ((2:ℝ≥0):ℝ)
  norm_num
  linarith [d.tx.2.1]

/-- The same two inequalities and closed elapsed interval as success-transfer.
The starting event is intersected before taking the indicator. -/
def Trial.success (c C : ℝ) : Set Ω :=
  {z | z ∈ d.cut ∧ ∀ v : ℝ≥0, v ≤ 2-d.t →
    c * (h + v)^H ≤ d.mass (v+d.t) z ∧ d.M (v+d.t) z ≤ C}

def Trial.hit (c C : ℝ) : Ω → ℝ := (d.success c C).indicator (fun _ => (1:ℝ))

theorem Trial.hit_binary (c C : ℝ) (z : Ω) :
    d.hit c C z = 0 ∨ d.hit c C z = 1 := by
  by_cases e : z ∈ d.success c C
  · exact Or.inr (Set.indicator_of_mem e _)
  · exact Or.inl (Set.indicator_of_notMem e _)

theorem Trial.low {r : ℝ≥0} (hr : r ∈ Icc d.t 2) {z : Ω}
    (hi : d.hit c C z = 1) : c * (h + r - d.t)^H ≤ d.mass r z := by
  have win : z ∈ d.success c C := by
    by_contra hn
    rw [Trial.hit, Set.indicator_of_notMem hn] at hi
    exact zero_ne_one hi
  have low := (win.2 (r-d.t) (tsub_le_tsub_right hr.2 d.t)).1
  rw [tsub_add_cancel_of_le hr.1, NNReal.coe_sub hr.1, ← add_sub_assoc] at low
  exact low

/-- No upper probability estimate is needed to get the pair bound. -/
def terminalCost (c H : ℝ) : ℝ := (c * (1/2:ℝ)^H)⁻¹

theorem terminalCost_pos (hc : 0 < c) (H : ℝ) : 0 < terminalCost c H := by
  unfold terminalCost
  positivity

theorem Trial.end_control (hc : 0 < c) (hH : 0 < H) (hh : 0 < h) (C : ℝ) :
    d.hit c C ≤ᵐ[P] terminalCost c H • d.M 2 := by
  have ht : (2:ℝ≥0) ∈ Icc d.t 2 := ⟨d.time,le_rfl⟩
  filter_upwards [d.mn 2 ht,d.dom 2 ht] with z hn hd
  rw [Pi.smul_apply,smul_eq_mul]
  rcases d.hit_binary c C z with e|e
  · rw [e]
    exact mul_nonneg (terminalCost_pos hc H).le hn
  · have floor := d.low ht e
    have len : (1/2:ℝ) ≤ h + ((2:ℝ≥0) : ℝ) - d.t := by
      norm_num
      linarith [d.tx.2.1]
    rw [e,terminalCost,← div_eq_inv_mul,le_div_iff₀ (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) len hH.le)
      hc.le).trans (floor.trans hd)

/-- Markov's bound at time 2 followed by the true martingale projection.
This is uniform also for the very small starting events. -/
theorem Trial.conditional (hc : 0 < c) (hH : 0 < H) (hh : 0 < h)
    (me : MeasurableSet (d.success c C)) :
    ∀ᵐ z ∂P, P[d.hit c C | F d.t] z ≤ terminalCost c H * d.M d.t z := by
  have hi : Integrable (d.hit c C) P :=
    (integrable_const (μ := P) (1:ℝ)).indicator me
  let a : Icc d.t (2:ℝ≥0) := ⟨d.t,le_rfl,d.time⟩
  let b : Icc d.t (2:ℝ≥0) := ⟨2,d.time,le_rfl⟩
  have hm : Integrable (d.M 2) P := d.mart.integrable b
  have last : P[d.M 2 | F d.t] =ᵐ[P] d.M d.t :=
    d.mart.condExp_ae_eq (show a ≤ b from d.time)
  have bound := condExp_mono (m := F d.t) hi (Integrable.smul (terminalCost c H) hm)
    (d.end_control hc hH hh C)
  have pull := condExp_smul (μ := P) (terminalCost c H) (d.M 2) (F d.t)
  filter_upwards [bound,pull,last] with z hb hp hl
  rw [hp,Pi.smul_apply,smul_eq_mul,hl] at hb
  exact hb

end SHEUnified.PairFive.Repair
