import Unified.L15Boundary.TrueBalance
import DS5TrialRun

/-! Connect the actual paired measures at the initial time to L17's
experiment. The early gate probability is its own independent problem. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing Group06.Disjoint
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace SHEUnified.PairFive.Separate
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h : ℝ} {J : ℕ}
    {p : Trial P F q H a K A h} {δ : Ω → State}
    {Ξ : Type w} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ}


theorem before_of_paired_measures {n : Trial P F q H a K A h} {X : Paths.Process Ω}
    {E : Type} [MeasurableSpace E] {fut : ℝ≥0 → Ω → E} {θ η : Ω → Ω}
    {b k p₀ : ℝ} (edits : EditsAt p n X fut θ η δ b)
    (prof : ∀ᵐ w ∂P.restrict p.cut, Profile p.x k A h (δ w) (X p.t w))
    (gate : ∀ᵐ w ∂P, 0 < p.w w → p₀ ≤ P[p.gate | F (p.t-h.toNNReal)] w)
    (tube : CanonicalTube p J) (mesh : h = s J) (small : h ≤ 1/8)
    (sch : FarPair.Schedule Ξ Q W p.t p.x p.J)
    (ν : ℝ≥0 → Ω → FiniteMeasure ℝ)
    (start : ∀ᵐ w ∂P.restrict p.cut, ν p.t w = δ w)
    (pair : ∀ v ∈ Icc p.t 2, ∀ r ∈ Icc p.t v, ∀ᵐ w ∂P,
      p.X v r w = ∫ y, FarPair.survival Q W p.J r v y ∂(ν r w).toMeasure) :
    DS5.Grid.Before.{u,w} p n X θ fut k b p₀ J :=
  ⟨⟨η,δ,edits,prof,Ξ,inferInstance,Q,inferInstance,W,sch.brownian,
      mean_from_start tube mesh small sch ν start pair⟩,gate⟩

end SHEUnified.PairFive.Separate
