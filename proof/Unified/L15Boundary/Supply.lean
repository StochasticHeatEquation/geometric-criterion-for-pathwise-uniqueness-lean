import DS5Experiment
import Unified.L15Boundary.Schedule

/-! The witnesses of compactness, including the limiting probability
space, may depend on all chosen thresholds and on the subsequence.
No detected event or pair of solutions is part of either input. -/

open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels)
open scoped NNReal ENNReal ProbabilityTheory
open Unified.Couple Unified.Stable Unified.Theory07.Killing
open DS5.Grid DS5.Detection DS5.Ordered
noncomputable section
namespace SHEUnified.PairFive.Separate
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w v t

def WhiteSupply (γ k β H q b A : ℝ) (hq : 2 < q) (μ : State) : Prop :=
  ∀ (R η K₀ : ℝ) (ξ₀ R₀ : ℝ → ℝ), 0 < R → 0 < η → 1 ≤ K₀ →
    (∀ h, 0 < ξ₀ h ∧ 0 < R₀ h) →
    ∃ K : ℝ, K₀ ≤ K ∧ ∃ (hk : 0 < K) (D : ℝ)
      (Z : ℕ → Stage.{u,w} q H (k+1/2) β K A D hq hk)
      (X : ∀ i, Paths.Process (Z i).Ω)
      (T : ∀ i, labels (Z i).h → (Z i).Ω → (Z i).Ω)
      (G : ∀ i, GaussianAt (Z i)) (L : ℝ≥0) (p₀ m₀ σ : ℝ),
      0 < p₀ ∧ 0 < m₀ ∧ 0 < σ ∧ Tendsto (fun i => (Z i).h) atTop (𝓝 0) ∧
      (∀ i, (Z i).h < min σ η →
        WhiteExperiment (Z i) (X i) (T i) (G i) γ (ξ₀ (Z i).h) (R₀ (Z i).h) k b R p₀ μ) ∧
      (∀ i, (Z i).h < min σ η → Rectangle (Z i) (T i) L m₀) ∧
      ∃ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
        (N : WhiteNoise P F) (Y : Paths.Process Ω) (x : Paths.Field Ω),
        Gaussian.Solution N γ μ Y x ∧
        AtTwo Z X (fun i => letI := (Z i).m; letI := (Z i).pr; whiteCode (G i))
          P Y (whiteCode N)

def MarkSupply (j : Stable.Index) (γ k β H q b A : ℝ) (hq : 2 < q) (μ : State) : Prop :=
  ∀ (R η K₀ : ℝ) (ξ₀ R₀ : ℝ → ℝ), 0 < R → 0 < η → 1 ≤ K₀ →
    (∀ h, 0 < ξ₀ h ∧ 0 < R₀ h) →
    ∃ K : ℝ, K₀ ≤ K ∧ ∃ (hk : 0 < K) (D : ℝ)
      (Z : ℕ → Stage.{u,w} q H (k+1/2) β K A D hq hk)
      (X : ∀ i, Paths.Process (Z i).Ω)
      (T : ∀ i, labels (Z i).h → (Z i).Ω → (Z i).Ω)
      (G : ∀ i, PoissonAt j (Z i)) (L : ℝ≥0) (p₀ m₀ σ B₀ : ℝ),
      0 < p₀ ∧ 0 < m₀ ∧ 0 < σ ∧ Tendsto (fun i => (Z i).h) atTop (𝓝 0) ∧
      (∀ i, (Z i).h < min σ η →
        MarkExperiment (Z i) (X i) (T i) (G i) γ (ξ₀ (Z i).h) (R₀ (Z i).h) k b R p₀ B₀ μ) ∧
      (∀ i, (Z i).h < min σ η → Rectangle (Z i) (T i) L m₀) ∧
      ∃ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
        (N : MarkedPRM j P F) (Y : Paths.Process Ω) (x : Paths.Field Ω),
        LocalSolution N γ μ Y x ∧
        AtTwo Z X (fun i => letI := (Z i).m; letI := (Z i).pr; jumpCode (G i))
          P Y (jumpCode N)

end SHEUnified.PairFive.Separate
