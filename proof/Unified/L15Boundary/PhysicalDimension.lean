import Unified.L15Boundary.DyadicActual
import Unified.L15Boundary.BoxActual
import Unified.L15Boundary.DimensionThreshold

/-! Physical boundary conclusions, deterministic dimension and threshold.
The return and boundary exponents are selected before the solution. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v u
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law
variable {α γ ρ η : ℝ} {K : Law} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}
open Unified.Theory14
set_option maxHeartbeats 2500000


theorem physical_full (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ (K : Law) (ρ : ℝ) (Φ : FM → ℝ) (G : Measure ℝ → ℝ),
      Group12.PaperWitness.{v} α γ K ρ Φ G ∧ BoundaryConclusions.{v} K α γ ρ Φ ∧
      Unified.DotTakeover.BoxTail.LiteralExtension Φ ∧
      (∀ η, SomeReturn.{u} α γ η ↔ η = ρ) ∧
      1-2*ρ ∈ Ioo (0:ℝ) 1 ∧
      (1-2*ρ ≤ (3-α)/(α*(1-γ)) - 1 ↔ 1 ≤ scaling α γ + ρ) ∧
      (1-2*ρ = (3-α)/(α*(1-γ)) - 1 ↔ scaling α γ + ρ = 1) ∧
      ((3-α)/(α*(1-γ)) - 1 < 1-2*ρ ↔ scaling α γ + ρ < 1) := by
  let s := selectSpectrum ha hg
  exact ⟨s.kernel,s.rho,s.eigenfunction,s.extension,witness_in_universe ha hg s.witness,
    physical_boundary_conclusions ha hg s.witness,paper_literal_extension s.witness,
    fun _ => exact_return_iff ha hg,dimension_range ha hg,threshold_iff ha hg,
    threshold_equality ha hg,separation_iff ha hg⟩

theorem physical_mass_dimension (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω} (hm : μ ≠ 0)
    (sol : Power P F α γ μ X u) (T : ℝ) (ht : 0 < T) :
    let s := selectSpectrum ha hg
    ∃ B : Ω → Measure ℝ,
      BoundaryMass P s.eigenfunction X (scaling α γ) s.rho T B ∧
      ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
        (∀ σ : ℝ, 0 < σ → σ < dimensionOf ha hg →
          ∀ a b : ℝ, energy (B w) σ a b < ∞) ∧
        (∃ z : ℝ → ℝ≥0, Continuous z ∧
          (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure z) ∧
        ∀ z : ℝ → ℝ≥0, Continuous z →
          (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure z →
          (B w).support = frontier {y | (z y : ℝ) = 0} ∧
          ∀ I : Set ℝ, IsOpen I → ((B w).support ∩ I).Nonempty →
            dimH ((B w).support ∩ I) = ENNReal.ofReal (dimensionOf ha hg) := by
  let s := selectSpectrum ha hg
  obtain ⟨B,_,mass⟩ := physical_dyadic_mass s.witness
    (power_kernel (s.actual ha hg) sol) hm ht
  refine ⟨B,mass,?_⟩
  filter_upwards [mass.2.1,mass.2.2,fixed_time_dimension ha hg hm sol T ht]
    with w lim est dim
  refine ⟨lim.1,est.1,dim.1,?_⟩
  intro z hz eq
  have supp := est.2.2 z hz eq
  refine ⟨supp,?_⟩
  rw [supp]
  exact dim.2 z hz eq

end SHEUnified.BoundaryFive
