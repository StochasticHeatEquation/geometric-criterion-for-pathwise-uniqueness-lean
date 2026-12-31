import Unified.Local16.AncestorRelativeSequence14
import Unified.Local16.AncestorCeilOrdinary14
import Unified.Local16.AncestorLiteral14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
open Exterior


theorem lateExact_mem (N i : ℕ) :
    i ∈ lateExact N ↔ (N:ℝ)/2 ≤ i ∧ i ≤ N := by
  rw [lateExact,Finset.mem_Icc]
  have h : (N+1)/2 ≤ i ↔ N ≤ 2*i := by omega
  rw [h]
  constructor
  · intro h'
    exact ⟨by linarith [show (N:ℝ) ≤ 2*(i:ℝ) by exact_mod_cast h'.1],h'.2⟩
  · intro h'
    exact ⟨by exact_mod_cast (show (N:ℝ) ≤ 2*(i:ℝ) by linarith [h'.1]),h'.2⟩

theorem relative_grid_error_zero_exact (N : ℕ) (C : ℝ) (ε : ℕ → ℕ → ℝ)
    (hε : ∀ i ∈ lateExact N, Tendsto (fun n => ε n (i-3)) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ i ∈ lateExact N, (2^(i-3):ℝ)*ε n (i-3))/C) atTop (𝓝 0) := by
  have hh (i : ℕ) (hi : i ∈ lateExact N) :
      Tendsto (fun n => (2^(i-3):ℝ)*ε n (i-3)) atTop (𝓝 0) := by
    simpa using (hε i hi).const_mul (2^(i-3):ℝ)
  have hsum : Tendsto (fun n => ∑ i ∈ lateExact N, (2^(i-3):ℝ)*ε n (i-3)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (lateExact N) hh
  simpa using hsum.div_const C

theorem relative_grid_error_le_exact {N n : ℕ} {C M : ℝ} (hC : 0 < C) (hM : 0 < M)
    (err : ℕ → ℝ) (ε : ℕ → ℕ → ℝ)
    (he : ∀ i ∈ lateExact N, err (i-3) ≤ M*ε n (i-3)) :
    (∑ i ∈ lateExact N, (2^(i-3):ℝ)*(err (i-3)/M))/C ≤
      (∑ i ∈ lateExact N, (2^(i-3):ℝ)*ε n (i-3))/C := by
  apply div_le_div_of_nonneg_right _ hC.le
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    ((div_le_iff₀ hM).mpr (by simpa [mul_comm] using he i hi)) (by positivity)

theorem ancestors_relative_sequence_exact {α γ C c : ℝ} (a : RootAux.Admissible α γ)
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
        c₀*(N:ℝ) - E n ≤ ∑ i ∈ lateExact N, (h i)^(-a₀) * physicalAncestorObs P X Y t M y L k C₃ i := by
  classical
  obtain ⟨L,C₃,c₀,hL,hC₃,hc₀,H⟩ := ancestors_ordinary_exact a hC hc
  refine ⟨L,C₃,c₀,hL,hC₃,hc₀,?_⟩
  filter_upwards [H,eventually_ge_atTop (6:ℕ)] with N hN hn
  intro ε hε hlim
  have hlate (i : ℕ) (hi : i ∈ lateExact N) : i-3 < N-2 := by
    have hi' := Finset.mem_Icc.mp hi
    omega
  refine ⟨fun n => (∑ i ∈ lateExact N, (2^(i-3):ℝ)*ε n (i-3))/C,
    fun n => div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hε _ _)) hC.le,
    relative_grid_error_zero_exact N C ε (fun i hi => hlim _ (hlate i hi)),?_⟩
  intro n Ω m P pr F cp rc d b M hM π₀ hpπ p hp X Y u v hX hY t ht ht' y hy k a₀ ζ hcoarse err hErr hShort
  have H' := hN (d:=d) (b:=b) hM π₀ p hp hX hY t ht ht' y hcoarse err
    (fun i hi => (hErr i hi).1) (fun i hi => by rw [gridRem_dyadic ht i hi]; exact hShort i hi)
  have e := relative_grid_error_le_exact hC hM err ε (n:=n) (N:=N) (fun i hi => (hErr _ (hlate i hi)).2)
  exact (sub_le_sub_left e _).trans H'

#print axioms lateExact_mem
#print axioms relative_grid_error_zero_exact
#print axioms relative_grid_error_le_exact
#print axioms ancestors_relative_sequence_exact
end Unified.Local16.Ancestor14
