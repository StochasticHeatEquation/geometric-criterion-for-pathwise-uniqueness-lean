import Unified.Local16.CutSize
import Unified.Local16.MassQuarter

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

open SheTheorem
variable {d b L : ℝ} {g : ℝ → ℝ}

variable {S : Set ℝ} {R q m₀ : ℝ}

variable {H : Ω → ℝ≥0 → ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}

variable {η γ δ K N : ℝ} {n : ℕ}

def testsFail (c : Control a) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (f : Fin n → ℝ → ℝ) (η : ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | ∃ i, η ≤ |c.terminalErr μ X (f i) T ω|}

def success (A : ℝ → ℝ) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (f : Fin n → ℝ → ℝ) (d m₀ η : ℝ) (T : ℝ≥0) : Set Ω :=
  {ω | (∀ i, |pair (X T ω) (f i) - pair μ (fun x => Real.exp (A x) * f i x)| < η) ∧
    pair (X T ω) (heatKernel (d/2)) ≤ massThreshold A m₀}

theorem success_meas (ha : Adapted F X) (μ : FiniteMeasure ℝ)
    {f : Fin n → ℝ → ℝ} (h : ∀ i, Profile c d b L (f i)) (hd : 0 < d) (m₀ η : ℝ) (T : ℝ≥0) :
    MeasurableSet (success c.A μ X f d m₀ η T) := by
  have hx : Measurable (X T) := (ha T).mono (F.le T) le_rfl
  have hm : MeasurableSet {ω | ∀ i, |c.terminalErr μ X (f i) T ω| < η} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt
      (continuous_abs.measurable.comp ((h i).terminal_meas hd μ ha T)) measurable_const
  exact hm.inter (measurableSet_le ((heat_pair_meas (by positivity : 0 < d/2)).comp hx)
    measurable_const)

theorem tests_quarter {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Fin n → ℝ → ℝ} {C e : ℝ} (hη : 0 < η)
    (hi : ∀ i, Integrable (c.terminalErr μ X (f i) T) ν ∧
      (∫ ω, |c.terminalErr μ X (f i) T ω| ∂ν) ≤
        C * (c.δ + c.δ ^ e + c.N^(1-q) * c.δ^(-q/2)))
    (hb : testBudget n C e q c.δ c.N ≤ η/4) :
    ν.real (c.testsFail μ X f η T) ≤ 1/4 := by
  let Y := fun ω => ∑ i, |c.terminalErr μ X (f i) T ω|
  have hY : Integrable Y ν := integrable_finsetSum _ (fun i _ => (hi i).1.abs)
  have hn : 0 ≤ᵐ[ν] Y := ae_of_all _ fun ω => Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hs : c.testsFail μ X f η T ⊆ {ω | η ≤ Y ω} := by
    rintro ω ⟨i,hω⟩
    exact hω.trans (Finset.single_le_sum
      (f := fun k => |c.terminalErr μ X (f k) T ω|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i))
  have he : (∫ ω, Y ω ∂ν) ≤ testBudget n C e q c.δ c.N := by
    unfold Y
    rw [integral_finsetSum _ (fun i _ => (hi i).1.abs)]
    apply le_trans (Finset.sum_le_sum fun i _ => (hi i).2)
    simp [testBudget]
  refine (measureReal_mono hs).trans (le_of_mul_le_mul_left ?_ hη)
  exact (mul_meas_ge_le_integral_of_nonneg hn hY η).trans (he.trans (hb.trans_eq (by ring)))

theorem JumpTilt.success_half [F.IsRightContinuous]
    (j : JumpTilt c D μ X u l I Z Q) (sol : LocalSolution D c.γ μ X u)
    (hd : 16 ≤ d) (hT : (T:ℝ) < 1) (hδ : (T:ℝ) = c.δ)
    (hm : pair μ (heatKernel d) ≤ m₀) {f : Fin n → ℝ → ℝ}
    (ht : (Q T).real (c.testsFail μ X f η T) ≤ 1/4) :
    1/2 ≤ (Q T).real (success c.A μ X f d m₀ η T) := by
  have : IsProbabilityMeasure (Q T) := j.probability T
  let E := success c.A μ X f d m₀ η T
  let B := {ω | massThreshold c.A m₀ < pair (X T ω) (heatKernel (d/2))}
  have hu : univ ⊆ E ∪ (c.testsFail μ X f η T ∪ B) := by
    intro ω _
    by_cases hh : ∀ i, |c.terminalErr μ X (f i) T ω| < η
    · rcases le_or_gt (pair (X T ω) (heatKernel (d/2))) (massThreshold c.A m₀) with hw|hw
      · exact Or.inl ⟨hh,hw⟩
      · exact Or.inr (Or.inr hw)
    · push Not at hh
      exact Or.inr (Or.inl hh)
  have hx := (measureReal_mono (μ := Q T) hu).trans
    (measureReal_union_le (μ := Q T) E (c.testsFail μ X f η T ∪ B))
  rw [probReal_univ] at hx
  have hy := (measureReal_union_le (μ := Q T) (c.testsFail μ X f η T) B).trans
    (add_le_add ht (j.mass_fail sol hd hT hδ hm))
  change 1/2 ≤ (Q T).real E
  linarith

end Unified.Local16.Control
