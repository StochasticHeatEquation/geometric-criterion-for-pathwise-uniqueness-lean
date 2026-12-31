import Unified.L15Boundary.LiteralReturn
import Unified.L15Boundary.SpectralMass
import Unified.L15Boundary.Covariance

/-! Simultaneous conclusions. All constants and the two exponents refer
to the same selected spectral transition and eigenfunction. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section

namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    {K : Law} {Φ : FM → ℝ} {α γ k T ρ A D θ M b : ℝ}

open Unified.Theory14

/-- Uniformly over all solutions and all versions of their density. -/
def HitConclusion (α γ ρ : ℝ) : Prop :=
  ∀ (μ : FM), μ ≠ 0 → ∀ T : ℝ, 0 < T →
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {X : Paths.Process Ω} {u : Paths.Field Ω}, Power P F α γ μ X u →
      ∀ z : Ω → ℝ → ℝ≥0, (∀ᵐ w ∂P, Continuous (z w) ∧
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure (z w)) →
      ∀ x r : ℝ, 0 < r → r ≤ Real.sqrt T →
        P.real {w | (frontier {y | (z w y : ℝ) = 0} ∩ Ioo (x-r) (x+r)).Nonempty} ≤
          C * r^(2*ρ)

/-- Every finite restart state is permitted, including zero. -/
def KernelCovariance (K : Law) (α γ : ℝ) (Φ : FM → ℝ) : Prop :=
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (π : FM) (s r x y : ℝ),
      0 < s → r ∈ Icc (s/2) s → x ≠ y →
      |covAt (K (s-r).toNNReal π) Φ r (scaling α γ) x y| ≤
        covCost π s (scaling α γ) x y C c

/-- Conditional covariance given the actual past. -/
def PathCovariance (α γ : ℝ) (Φ : FM → ℝ) : Prop :=
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
      Power P F α γ μ X u → ∀ T s r x y : ℝ,
      0 < s → s ≤ T → r ∈ Icc (s/2) s → x ≠ y →
      let k := scaling α γ
      let f := atZoom Φ X k r T x
      let g := atZoom Φ X k r T y
      let t := (T-s).toNNReal
      ∀ᵐ w ∂P, |P[f*g | F t] w - P[f | F t] w * P[g | F t] w| ≤
        covCost (X t w) s k x y C c

/-- A single version serves the limit, every compact interval, every
subcritical positive energy and all continuous density versions. -/
def MassConclusion (α γ ρ : ℝ) (Φ : FM → ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}, μ ≠ 0 →
    Power P F α γ μ X u → ∀ T : ℝ, 0 < T →
      ∃ B : Ω → Measure ℝ, BoundaryMass P Φ X (scaling α γ) ρ T B

structure BoundaryConclusions (K : Law) (α γ ρ : ℝ) (Φ : FM → ℝ) : Prop where
  exponent : ρ ∈ Ioo (0:ℝ) (1/2)
  returns : SomeReturn.{v} α γ ρ
  uniformReturn : ReturnExponent.{v} α γ ρ
  hit : HitConclusion.{v} α γ ρ
  kernel : KernelCovariance K α γ Φ
  covariance : PathCovariance.{v} α γ Φ
  mass : MassConclusion.{v} α γ ρ Φ
  dimension : BoundaryExponent.{v} α γ ρ

set_option maxHeartbeats 2500000 in
theorem boundaries_of_spectrum (law : Local17.Physical.actualLaw.{v} K α γ)
    (sp : Spectrum K (scaling α γ) ρ Φ) :
    BoundaryConclusions.{v} K α γ ρ Φ := by
  obtain ⟨hp,hu,_,_,ret,dim⟩ := dimension_of_spectrum law sp
  obtain ⟨A,D,hA,hD,bound,spec⟩ := sp.hit_constants
  obtain ⟨M,θ,hθ,reg⟩ := sp.holder
  refine ⟨⟨hp,hu⟩,some_return law ret,ret,?_,
    boundary_covariance_kernel law sp.meas sp.dom hθ reg,
    boundary_covariance law sp.meas sp.dom hθ reg,?_,dim⟩
  · intro μ hm T ht
    exact boundary_hit law hm ht hA hD bound spec
  · intro Ω m P ip F rc fc μ X u hm sol T ht
    exact mass_from_spectrum (power_kernel law sol) hm ht sp

end SHEUnified.BoundaryFive
