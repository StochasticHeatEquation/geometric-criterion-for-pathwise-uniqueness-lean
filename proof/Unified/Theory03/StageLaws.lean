import Unified.Theory03.FixedObservation
import Actual.PowerMarginal
import StageLimit

open MeasureTheory Filter Set Unified Unified.Stable SheTheorem
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Slice
open CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Theory03.Terminal

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {δ : Index} {a γ : ℝ} {k : ℕ} {T : ℝ≥0}

open SHEClosed.Actual.PathSpace
attribute [local instance] Slice.measure_borel Slice.measure_countable

section
variable {Ωn : ℕ → Type} [mn : ∀ i, MeasurableSpace (Ωn i)] {Pn : ∀ i, Measure (Ωn i)}
    [∀ i, IsProbabilityMeasure (Pn i)] {Fn : ∀ i, Filtration ℝ≥0 (mn i)}
    [∀ i, (Fn i).IsComplete (Pn i)] {N : ℕ → ℕ}
    (D : ∀ i, MarkedPRM δ (Pn i) (Fn i)) (hn : ∀ i, 0 < N i) (μ : FiniteMeasure ℝ)

/-- Actual's stableLaw is defined on a Type 0 space. No common driver
across different indices is needed for this equality of individual laws. -/
theorem stable_stage_laws (hg : 1/δ.val ≤ γ) (hg' : γ < 1) (hT : 0 < T) :
    stageLaws D (fun i => truncated δ (hn i)) (.power (α:=δ.val)) hn
      (stable_range δ hg hg') μ T =
    fun i => stableLaw (D i) μ hg hg' hT (hn i) := by
  funext i
  apply ProbabilityMeasure.toMeasure_injective
  exact (fixed_map (D i) (truncated δ (hn i)) μ (.power (α:=δ.val)) (hn i)
    (stable_range δ hg hg') hT).symm
end

section
variable {Ωn : ℕ → Type*} [mn : ∀ i, MeasurableSpace (Ωn i)] {Pn : ∀ i, Measure (Ωn i)}
    [∀ i, IsProbabilityMeasure (Pn i)] {Fn : ∀ i, Filtration ℝ≥0 (mn i)}
    [∀ i, (Fn i).IsComplete (Pn i)] {N : ℕ → ℕ}
    (D : ∀ i, MarkedPRM δ (Pn i) (Fn i)) (hn : ∀ i, 0 < N i) (μ : FiniteMeasure ℝ)

/-- The same auxiliary PRM, the same relabelled atomic layer, and the
same power recipe are used on both sides at each index. -/
theorem gaussian_stage_laws (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) (hT : 0 < T) :
    stageLaws D (fun i => atomic δ (hn i)) (.power (α:=2)) hn
      (white_range hg hg') μ T =
    fun i => gaussianLaw (D i) μ hg hg' hT (hn i) := by
  funext i
  apply ProbabilityMeasure.toMeasure_injective
  exact (fixed_map (D i) (atomic δ (hn i)) μ (.power (α:=2)) (hn i)
    (white_range hg hg') hT).symm
end

/-- The observable in stateLimit is bounded continuous, with explicit
measurability. Weak convergence of the probability measures suffices. -/
theorem state_limit {A : ℕ → Marginal} {B : Marginal} (h : Tendsto A atTop (𝓝 B)) :
    stateLimit A B :=
  fun f _ => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f

#check stable_stage_laws
#print axioms stable_stage_laws
#check gaussian_stage_laws
#print axioms gaussian_stage_laws
#check state_limit
#print axioms state_limit
end Unified.Theory03.Terminal
