import Unified.DotTakeover.TerminalInterval.Bias

/-! Literal starts λ + m π₀, λ and the original reciprocal interval
test. The estimates are uniform in the pair and regularization. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open Unified.Local16
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal
namespace Unified.TerminalInterval
universe v

theorem original_start {l : ℝ} (hl : 0 < l) (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
    {lo hi : State} (h : hi.toMeasure = ENNReal.ofReal l • π₀ + lo.toMeasure) :
    ∃ ν : State, hi = lo + ν ∧ (ν.mass:ℝ) = l := by
  have e : (ENNReal.ofReal l • π₀) univ = ENNReal.ofReal l := by
    rw [smul_apply,smul_eq_mul,measure_univ,mul_one]
  let ν : State := ⟨ENNReal.ofReal l • π₀,⟨by rw [e]; exact ENNReal.ofReal_lt_top⟩⟩
  refine ⟨ν,?_,?_⟩
  · apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_add, add_comm lo.toMeasure]
    exact h
  · have H : ν.toMeasure univ = ENNReal.ofReal l := e
    rw [← ENNReal.coe_toReal,FiniteMeasure.ennreal_mass,H,ENNReal.toReal_ofReal hl.le]

theorem physical_biased {α γ p C : ℝ} (H : Biased.{v} α γ p C)
    {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {l : ℝ} (hl : 0 < l) (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
    {lo hi : State} (init : hi.toMeasure = ENNReal.ofReal l • π₀ + lo.toMeasure)
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    (x : SchemePath d b.scheme γ hi X u) (z : SchemePath d b.scheme γ lo Y v)
    (s h : ℝ≥0) (hh : 0 < h) (ht : s+h ≤ 2) (y : ℝ) :
    let k := powerIndex α γ
    let Q := Bias.law P (ratio X Y l) 2
    IsProbabilityMeasure Q ∧
    Q[fun w => pay k h y (Y (s+h) w) | F s] ≤ᵐ[Q]
      fun w => C * (1+level k h y (Y s w))^(-p) := by
  obtain ⟨ν,e,hν⟩ := original_start hl π₀ init
  rw [e] at x
  have hl' : 0 < (ν.mass:ℝ) := by rw [hν]; exact hl
  have H' := H (d:=d) (b:=b) (σ₀:=lo) (ν:=ν) x z hl' s h hh ht y
  rw [hν] at H'
  exact H'

/-- The original statement with the reciprocal indicator in the integral.
The sole deferred argument is the correlation part of laplace-order-proof. -/
theorem biased_literal {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) (corr : LaplaceOrderCorr.{v} α γ)
    (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
      {l : ℝ}, 0 < l → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
      {lo hi : State}, hi.toMeasure = ENNReal.ofReal l • π₀ + lo.toMeasure →
      ∀ {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      SchemePath d b.scheme γ hi X u → SchemePath d b.scheme γ lo Y v →
      ∀ s h : ℝ≥0, 0 < h → s+h ≤ 2 → ∀ y : ℝ,
        let k := powerIndex α γ
        let Q := Bias.law P (ratio X Y l) 2
        IsProbabilityMeasure Q ∧
        Q[fun w => Real.exp (-(∫ x, (Metric.ball y (Real.sqrt h)).indicator
          (fun _ => (1:ℝ)) x / (h:ℝ)^(k+1/2) ∂(Y (s+h) w).toMeasure)) | F s] ≤ᵐ[Q]
          fun w => C * (1+(h:ℝ)^(-k)*HeatStart.evolve (Y s w) h y)^(-p) := by
  obtain ⟨C,hC,H⟩ := biased_terminal_interval_laplace ha ha' hg hg'
    (orderOne_of_corr corr) p hp
  refine ⟨C,hC,?_⟩
  intro Ω m P hP F hF hR d b l hl π₀ hπ lo hi init X Y u v x z s h hh ht y
  have e := physical_biased (d:=d) (b:=b) H hl π₀ init x z s h hh ht y
  simpa only [pay, obs_integral, test_div, level] using e

theorem Biased.enlarge {α γ p C B : ℝ} (H : Biased.{v} α γ p C) (he : C ≤ B) :
    Biased.{v} α γ p B := by
  intro Ω m P hP F hF hR d b lo ν X Y u v x z hl s h hh ht y
  obtain ⟨pr,e⟩ := H (d:=d) (b:=b) x z hl s h hh ht y
  refine ⟨pr,?_⟩
  filter_upwards [e] with w hw
  exact hw.trans (mul_le_mul_of_nonneg_right he
    (Real.rpow_nonneg (add_nonneg zero_le_one (level_nonneg _ _ _ _)) _))

theorem uniform_p {α γ : ℝ} (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hg' : γ < 1) (order : OrderOne.{v} α γ) :
    ∃ R : ℝ → ℝ, ∀ p : ℝ, 0 < p → 0 < R p ∧ Biased.{v} α γ p (R p) := by
  have H := biased_terminal_interval_laplace ha ha' hg hg' order
  refine ⟨fun p => if h : 0 < p then (H p h).choose else 1,?_⟩
  intro p hp
  simpa only [dite_eq_left hp] using (H p hp).choose_spec

end Unified.TerminalInterval
