import Unified.Local16.AncestorParameters14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
open Exterior

/-- Exact original asymptotic order: uniform in the starting measures
and centers at each fixed dyadic grid. The hypothesis really is the
named o_n(m) relative additive error, not just absolute convergence.
The two physical analytic interfaces agree with the original named
coarse/short bounds and will be supplied by their actual production
theorems in the final wrapper. -/
theorem ancestors_relative_sequence {α γ C c : ℝ} (a : RootAux.Admissible α γ)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ L C₃ c₀ : ℝ, 1 < L ∧ 1 ≤ C₃ ∧ 0 < c₀ ∧
    ∀ᶠ N : ℕ in atTop,
    ∀ ε : ℕ → ℕ → ℝ, (∀ n i, 0 ≤ ε n i) →
      (∀ i, i < N-2 → Tendsto (fun n => ε n i) atTop (𝓝 0)) →
      ∃ E : ℕ → ℝ, (∀ n, 0 ≤ E n) ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ n : ℕ,
      ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
        {M : ℝ}, 0 < M → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
        (p : FM × FM), p.2.toMeasure = p.1.toMeasure + ENNReal.ofReal M • π₀ →
        ∀ {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
        SchemePath d b.scheme γ p.2 X u → SchemePath d b.scheme γ p.1 Y v →
        ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, |y| ≤ 1 →
        let k := powerIndex α γ
        let a₀ := k+1/2
        let ζ := terminalScale a₀ N
        c ≤ ((∫ w, payoff (Metric.ball y (r N)) ζ (Y t w) ∂P) -
          (∫ w, payoff (Metric.ball y (r N)) ζ (X t w) ∂P))/M →
        ∀ err : ℕ → ℝ, (∀ i < N-2, 0 ≤ err i ∧ err i ≤ M*ε n i) →
        (∀ i < N-2, OrdinaryShort α γ b (Metric.ball y (r N)) ζ
          (h (i+3)).toNNReal (C*(h (i+3))^(-a₀)) (err i)) →
        c₀*(N:ℝ) - E n ≤ ∑ i ∈ late N, (h i)^(-a₀) * physicalAncestorObs P X Y t M y L k C₃ i := by
  classical
  obtain ⟨L,C₃,c₀,hL,hC₃,hc₀,H⟩ := ancestors_ordinary a hC hc
  refine ⟨L,C₃,c₀,hL,hC₃,hc₀,?_⟩
  filter_upwards [H,eventually_ge_atTop (6:ℕ)] with N hN hn
  intro ε hε hlim
  have hlate (i : ℕ) (hi : i ∈ late N) : i-3 < N-2 := by
    have hi' := Finset.mem_Icc.mp hi
    omega
  refine ⟨fun n => (∑ i ∈ late N, (2^(i-3):ℝ)*ε n (i-3))/C,
    fun n => div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hε _ _)) hC.le,
    relative_grid_error_zero N C ε (fun i hi => hlim _ (hlate i hi)),?_⟩
  intro n Ω m P pr F cp rc d b M hM π₀ hpπ p hp X Y u v hX hY t ht ht' y hy k a₀ ζ hcoarse err hErr hShort
  have H' := hN (d:=d) (b:=b) hM π₀ p hp hX hY t ht ht' y hcoarse err
    (fun i hi => (hErr i hi).1) (fun i hi => by rw [gridRem_dyadic ht i hi]; exact hShort i hi)
  have e := relative_grid_error_le hC hM err ε (n:=n) (N:=N) (fun i hi => (hErr _ (hlate i hi)).2)
  exact (sub_le_sub_left e _).trans H'

#print axioms ancestors_relative_sequence
end Unified.Local16.Ancestor14
