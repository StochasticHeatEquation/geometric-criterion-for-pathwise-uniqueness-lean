import SHEUnified.R2.StablePair
import SHEUnified.R2.StableSources

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Stable Unified.Theory10

/-- Treat the initial random measure as the first impulse at time zero.
This permits localization of all input masses with a single budget. -/
def prependInitial
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ) (I : Inserts F n) :
    Inserts F (n+1) where
  time := Fin.cons (fun _ => ((0:ℝ≥0) : WithTop ℝ≥0)) I.time
  stop := by
    intro i
    cases i using Fin.cases with
    | zero => exact isStoppingTime_const F 0
    | succ j => exact I.stop j
  mass := Fin.cons ξ I.mass
  known := by
    intro i
    cases i using Fin.cases with
    | zero =>
      change Measurable[(isStoppingTime_const F 0).measurableSpace] ξ
      rwa [IsStoppingTime.measurableSpace_const]
    | succ j => exact I.known j

theorem prepend_initial_support
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω}
    {n : ℕ} {T : ℝ≥0} {U : Set ℝ} {ξ : Ω → FiniteMeasure ℝ}
    (hξ : Measurable[F 0] ξ) (I : Inserts F n)
    (hx : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, x ∈ U)
    (hi : ∀ᵐ ω ∂P, ∀ i, I.time i ω ≤ (T : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ U) :
    ∀ᵐ ω ∂P, ∀ i, (prependInitial hξ I).time i ω ≤ (T : WithTop ℝ≥0) →
      ∀ᵐ x ∂((prependInitial hξ I).mass i ω).toMeasure, x ∈ U := by
  filter_upwards [hx,hi] with ω h0 h i
  cases i using Fin.cases with
  | zero => exact fun _ => h0
  | succ j => exact h j

theorem prepend_initial_field
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (A : Option (ℝ × ℝ)) (T : ℝ≥0) {ξ : Ω → FiniteMeasure ℝ}
    (hξ : Measurable[F 0] ξ) (I : Inserts F n) :
    givenField (T := T) A 0 (.inserted .empty (prependInitial hξ I)) =
      givenField (T := T) A ξ (.inserted .empty I) := by
  have hz : ((0:ℝ≥0) : WithTop ℝ≥0).untopA = 0 :=
    WithTop.untopA_eq_untop (show ((0:ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)
  funext ω p
  have he : (if ((0:ℝ≥0) : WithTop ℝ≥0) < (p.1.toNNReal : WithTop ℝ≥0)
      then insertedKernel A 0 (ξ ω) p else 0) = startKernel A (ξ ω) p.1 p.2 := by
    by_cases ht : 0 < p.1
    · rw [ite_eq_left (WithTop.coe_lt_coe.mpr (Real.toNNReal_pos.mpr ht))]
      change startKernel A (ξ ω) (p.1 - ((0:ℝ≥0) : WithTop ℝ≥0).untopA) p.2 = _
      rw [hz,NNReal.coe_zero,sub_zero]
    rw [ite_eq_right (fun h => ht (Real.toNNReal_pos.mp (WithTop.coe_lt_coe.mp h)))]
    cases A <;> simp [startKernel,stableKernel,Unified.Theory10.Window.density,heatKernel,ht]
  have h0 : startKernel A ((0 : Ω → FiniteMeasure ℝ) ω) p.1 p.2 = 0 := by
    simp [startKernel]
  simp only [givenField,beforeInput,prependInitial,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,h0,
    zero_add]
  exact congrArg (· + _) he

theorem prepend_initial_read
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (A : Option (ℝ × ℝ)) (T : ℝ≥0) {ξ : Ω → FiniteMeasure ℝ}
    (hξ : Measurable[F 0] ξ) (I : Inserts F n) :
    givenStart (T := T) A 0 (.inserted .empty (prependInitial hξ I)) =
      givenStart (T := T) A ξ (.inserted .empty I) := by
  have hz : ((0:ℝ≥0) : WithTop ℝ≥0).untopA = 0 :=
    WithTop.untopA_eq_untop (show ((0:ℝ≥0) : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)
  funext s φ ω
  have he : ((0:ℝ≥0) : WithTop ℝ≥0) ≤ s := WithTop.coe_le_coe.mpr bot_le
  have h0 : startRead (0 : Ω → FiniteMeasure ℝ) (stableTest A s φ) ω = 0 := by
    simp [startRead,massRead]
  simp only [givenStart,givenValue,Pi.add_apply,impulseRead,prependInitial,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ,h0,zero_add,ite_eq_left he,impulseTest,hz]
  rfl

/-- This is equivalence of the full notions, including uniqueness against
arbitrary competing prefix solutions and every terminal formula. -/
theorem move_initial_to_insert
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α : Index} (D : MarkedPRM α P F)
    (A : Option (ℝ × ℝ)) (T : ℝ≥0) {ξ : Ω → FiniteMeasure ℝ}
    (hξ : Measurable[F 0] ξ) {n : ℕ} (I : Inserts F n)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (Y : ℝ≥0 → Ω → FiniteMeasure ℝ) :
    StableEvolution D A T c u 0 (.inserted .empty (prependInitial hξ I)) Y ↔
      StableEvolution D A T c u ξ (.inserted .empty I) Y := by
  unfold StableEvolution
  rw [prepend_initial_field A T hξ I,prepend_initial_read A T hξ I]

end SHEUnified.R2
