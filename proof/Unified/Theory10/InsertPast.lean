import Unified.Theory10.Insertion

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10
namespace Inserts
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {n : ℕ}
    (I : Inserts F n) {i j : Fin n} {ω : Ω} {B : ℝ≥0}

/-- Restrict the value observed at τ to an event visible at σ on which τ ≤ σ. -/
theorem visible {τ σ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ)
    (hσ : IsStoppingTime F σ) {E : Set Ω} (he : MeasurableSet[hσ.measurableSpace] E)
    (hl : ∀ ω ∈ E, τ ω ≤ σ ω) {α : Type*} [MeasurableSpace α] [Zero α]
    {f : Ω → α} (hf : Measurable[hτ.measurableSpace] f) :
    Measurable[hσ.measurableSpace] (E.indicator f) := by
  classical
  intro s hs
  have h := ((hτ.measurableSet_min_iff hσ _).mp (hτ.measurableSet_inter_le hσ _ (hf hs))).2
  have eq : E.indicator f ⁻¹' s =
      ((f ⁻¹' s ∩ {ω | τ ω ≤ σ ω}) ∩ E) ∪ ((fun _ : Ω => (0 : α)) ⁻¹' s ∩ Eᶜ) := by
    ext w
    by_cases hw : w ∈ E
    · simp [hw,hl w hw]
    simp [hw]
  rw [eq]
  exact (h.inter he).union ((measurable_const hs).inter he.compl)

def key (ω : Ω) (i : Fin n) : WithTop ℝ≥0 ×ₗ Fin n := toLex (I.time i ω,i)

theorem key_inj (ω : Ω) : Function.Injective (I.key ω) := by
  intro i j h
  exact congrArg (fun p : WithTop ℝ≥0 ×ₗ Fin n => (ofLex p).2) h

theorem earlier_iff : I.key ω j < I.key ω i ↔
    I.time j ω < I.time i ω ∨ I.time j ω = I.time i ω ∧ j < i :=
  Prod.Lex.toLex_lt_toLex

theorem earlier_time (h : I.key ω j < I.key ω i) : I.time j ω ≤ I.time i ω :=
  ((I.earlier_iff).mp h).elim (fun h => h.le) (fun h => h.1.le)

theorem earlier_known (i j : Fin n) :
    MeasurableSet[(I.stop i).measurableSpace] {ω | I.key ω j < I.key ω i} := by
  by_cases h : j < i
  · have eq : {ω | I.key ω j < I.key ω i} = {ω | I.time j ω ≤ I.time i ω} := by
      ext w
      simp only [mem_ofPred_eq,I.earlier_iff,h,and_true,le_iff_lt_or_eq]
    rw [eq]
    exact (I.stop j).measurableSet_stopping_time_le (I.stop i)
  have eq : {ω | I.key ω j < I.key ω i} = {ω | I.time i ω ≤ I.time j ω}ᶜ := by
    ext w
    simp [I.earlier_iff,h]
  rw [eq]
  exact ((I.stop i).measurableSet_le_stopping_time (I.stop j)).compl

theorem earlier_mass (i j : Fin n) :
    Measurable[(I.stop i).measurableSpace]
      ({ω | I.key ω j < I.key ω i}.indicator (I.mass j)) :=
  visible (I.stop j) (I.stop i) (I.earlier_known i j) (fun _ h => I.earlier_time h) (I.known j)

def prior (i : Fin n) (ω : Ω) :=
  ∑ j : Fin n, if I.key ω j < I.key ω i then (I.mass j ω).mass else 0

theorem mass_known : Measurable (fun μ : FiniteMeasure ℝ => μ.mass) :=
  (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtypeVal |>.ennreal_toNNReal

theorem prior_known (i : Fin n) : Measurable[(I.stop i).measurableSpace] (I.prior i) := by
  apply Finset.measurable_fun_sum
  intro j _
  convert mass_known.comp (I.earlier_mass i j) using 1
  ext w
  by_cases h : I.key w j < I.key w i <;> simp [h]

end Inserts
end Unified.Theory10
