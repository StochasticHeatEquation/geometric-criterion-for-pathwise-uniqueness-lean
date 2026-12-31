import Unified.Laplace30.CoarsePhysicalProof

/-! Ordinary physical increments on the specified pair of paths. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Local16.Window05 (massPower)
open Unified.Laplace30 hiding State
open Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.AncestorPhysical30
universe u
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {α γ : ℝ} {Ω : Type u} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {D : ClockRoot.Driver P F α}
    {b : Fixed α}

/-- This is the terminal integral on the original probability space. -/
def pathF (P : Measure Ω) (Z : Paths.Process Ω) (T : ℝ≥0) (J : Set ℝ) (ζ : ℝ) :=
  ∫ ω, Real.exp (-((Z T ω).toMeasure.real J / ζ)) ∂P

theorem payoff_pathF (P : Measure Ω) (Z : Paths.Process Ω) (T : ℝ≥0)
    {J : Set ℝ} (mJ : MeasurableSet J) (ζ : ℝ) :
    (∫ ω, payoff (windowTest J ζ) (Z T ω) ∂P) = pathF P Z T J ζ := by
  simp only [payoff,window_obs mJ,pathF]

/-- The coarse constant is uniform over all drivers, paths, starts and admissible windows. -/
theorem raw_coarse {H C₀ B : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (hH : 32 ≤ H) (hC : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (b : Fixed α) (T : ℝ≥0), 1 ≤ T → T ≤ 2 →
    ∀ (Ω : Type u) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : Filtration ℝ≥0 m) [F.IsComplete P] [F.IsRightContinuous]
      (D : ClockRoot.Driver P F α),
    ∀ μ π₀ : State, (∫ x, heatKernel H x ∂μ.toMeasure) ≤ C₀ →
    IsProbabilityMeasure π₀.toMeasure → Integrable (fun x : ℝ => x^2) π₀.toMeasure →
    (∫ x, x^2 ∂π₀.toMeasure) ≤ B →
    ∀ J : Set ℝ, MeasurableSet J → J ⊆ Icc (-2:ℝ) 2 →
    ∀ ζ M : ℝ, 0 < ζ → ζ ≤ 1 → ζ ≤ volume.real J → 0 < M → M ≤ 1 →
    b.ξ ≤ ζ →
    let R := 3 + Real.sqrt (24 * (2/(α-α*γ)))
    Icc (-R) R ⊆ b.A →
    ∀ (X Y : Paths.Process Ω) (v w : Paths.Field Ω),
    SchemePath D b.scheme γ (μ + M.toNNReal • π₀) X v →
    SchemePath D b.scheme γ μ Y w →
    c ≤ (pathF P Y T J ζ - pathF P X T J ζ) / M := by
  obtain ⟨c,hc,h⟩ := coarse_increment_physical.{u} ha hg hH hC hB
  refine ⟨c,hc,?_⟩
  intro b T ht ht' Ω ms P ip F iF jF D μ π₀ hμ hp hi hm J mJ hJ ζ M hζ hζ' hl hM hM' hξ R hA X Y v w hx hy
  have z := h (ofFixed b) T (by exact_mod_cast ht) (by exact_mod_cast ht')
    Ω P F D μ π₀ hμ hp hi hm J mJ hJ ζ M hζ hζ' hl ⟨hM.le,hM'⟩ hξ hA X Y v w hx hy
  rw [payoff_pathF P Y T mJ, payoff_pathF P X T mJ] at z
  exact (le_div_iff₀ hM).mpr z

end Unified.AncestorPhysical30
