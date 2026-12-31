import Unified.Theory12.Remove
import Unified.Theory12.Fields

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

open ProbabilityTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

theorem uncondition_joint (D : Stable.MarkedPRM a P F) {T : Set ℝ≥0} {B : Set ℝ}
    (hT : MeasurableSet T) (hB : MeasurableSet B) (ht : clockMeasure T ≠ ∞)
    (hb : volume B ≠ ∞) {ι : Type*} [Countable ι]
    {M : ℕ → Ω → ι → FiniteMeasure ℝ} {N : Ω → ι → FiniteMeasure ℝ}
    (h : ∀ k i j, TendstoInMeasure (P[|quiet D (largeWindow a hT hB ht hb k)])
      (fun n ω => observe (probe j) (M n ω i)) atTop (fun ω => observe (probe j) (N ω i))) :
    ∀ s : ℕ → ℕ, StrictMono s → ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n => M (s (r n)) ω) atTop (𝓝 (N ω)) :=
  joint_weak_subseq (fun i j => remove_large D hT hB ht hb (fun k => h k i j))

/-- The two coordinates share the same subsequence. Only the nonnegative product
uses Fatou. Its limiting integrability follows from the finite inequalities. -/
theorem correlation_from_pairings (ν : Measure ℝ) [IsFiniteMeasure ν]
    {v : ℝ} (hv : 0 < v) (g : ℝ →ᵇ ℝ) (ψ : FiniteMeasure ℝ →ᵇ ℝ)
    {M : ℕ → Ω → Bool → FiniteMeasure ℝ} {N : Ω → Bool → FiniteMeasure ℝ}
    (h : ∀ i j, TendstoInMeasure P (fun n ω => observe (probe j) (M n ω i)) atTop
      (fun ω => observe (probe j) (N ω i)))
    (hm : ∀ n, AEStronglyMeasurable (fun ω => ψ (M n ω false)) P)
    (hi : ∀ n, Integrable (fun ω =>
      increment g (M n ω true) (M n ω false) * ψ (M n ω false)) P)
    (hp : ∀ n, ∀ᵐ ω ∂P, 0 ≤ increment g (M n ω true) (M n ω false) * ψ (M n ω false))
    (hfin : ∀ᶠ n in atTop,
      (∫ ω, increment g (M n ω true) (M n ω false) * ψ (M n ω false) ∂P) ≤
        factor (n+1) v ν g * ∫ ω, ψ (M n ω false) ∂P) :
    Integrable (fun ω => increment g (N ω true) (N ω false) * ψ (N ω false)) P ∧
    (∫ ω, increment g (N ω true) (N ω false) * ψ (N ω false) ∂P) ≤
      (∫ y, ∫ x, heatKernel v (x-y) * g x ∂volume ∂ν) * ∫ ω, ψ (N ω false) ∂P := by
  obtain ⟨s,hs,hu⟩ := joint_weak_subseq (M := M) (N := N) h id strictMono_id
  have hc : Continuous (fun z : Bool → FiniteMeasure ℝ => ψ (z false)) :=
    ψ.continuous.comp (continuous_apply false)
  have hl : Tendsto (fun n => ∫ ω, ψ (M (s n) ω false) ∂P) atTop
      (𝓝 (∫ ω, ψ (N ω false) ∂P)) := by
    refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun _ => hm _)
      ⟨‖ψ‖, Eventually.of_forall fun _ => ae_of_all _ fun _ => ψ.norm_coe_le_norm _⟩ ?_
    exact hu.mono fun _ hw => (hc.tendsto _).comp hw
  have hd : Continuous (fun z : Bool → FiniteMeasure ℝ => increment g (z true) (z false)) :=
    increment_continuous g (continuous_apply true) (continuous_apply false)
  refine fatou_bound (F := fun n ω =>
    increment g (M (s n) ω true) (M (s n) ω false) * ψ (M (s n) ω false))
    (fun _ => hi _) (fun _ => hp _) ?_
    ((((factor_limit ν hv g).comp (tendsto_add_atTop_nat 1)).comp hs.tendsto_atTop).mul hl)
    (hs.tendsto_atTop.eventually hfin)
  exact hu.mono fun _ hw => ((hd.tendsto _).comp hw).mul ((hc.tendsto _).comp hw)

end Unified.Theory12
