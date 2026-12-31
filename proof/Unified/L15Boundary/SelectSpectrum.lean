import Unified.L15Boundary.SurvivalActual
import Unified.L15Boundary.BranchEndpoint
import Unified.L15Boundary.CanonicalReturn
import L14SpectralFull

/-! Fix the entire spectral tuple before quantifying the universe of the
solution.  A change of the probability space never reselects the exponent. -/
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEUnified.BoundaryFive
universe v u
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law
variable {α γ ρ η : ℝ} {K : Law} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}

theorem endpoint_actual : EndpointSplit α γ :=
  fun eq i hi hg => CriticalRange.critical_split_at
    CriticalRange.stable_reading_actual eq i hi hg

theorem step_actual (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) : OneStep α γ := by
  obtain ⟨K,law⟩ := law_of_range.{0} ha.1 ha.2 hg.1 hg.2
  exact ⟨K,law,survival_one_step ha hg K law⟩

theorem boundaries_full (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    WitnessedBoundary.{v} α γ :=
  boundaries_of_one_step ha hg (step_actual ha hg)

/-- The ordered F10/K10 proof gives the same target independently. -/
theorem boundaries_ordered (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    WitnessedBoundary.{v} α γ := by
  obtain ⟨K,ρ,H,G,w⟩ := Group12.spectral_full.{v} ha hg
  exact ⟨K,ρ,H,G,w,boundaries_of_paper ha hg w⟩

structure Selected (α γ : ℝ) where
  kernel : Law
  rho : ℝ
  eigenfunction : FM → ℝ
  extension : Measure ℝ → ℝ
  witness : Group12.PaperWitness.{0} α γ kernel rho eigenfunction extension

def selectSpectrum (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) : Selected α γ :=
  Classical.choice (show Nonempty (Selected α γ) from by
    obtain ⟨K,ρ,H,G,w⟩ := Group12.spectral_from_local_survival.{0} ha hg
      (survival_one_step ha hg)
    exact ⟨⟨K,ρ,H,G,w⟩⟩)

/-- Only the universes of the actual-law comparison and original weak
solutions change.  The other fields retain their original witnesses. -/
theorem witness_in_universe (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (w : Group12.PaperWitness.{u} α γ K ρ Φ G) :
    Group12.PaperWitness.{v} α γ K ρ Φ G := by
  obtain ⟨J,actual,uniq,_⟩ := SHEUnified.ZoomHits.zoom_boundary_hits_power.{v} ha hg
  have same := unique_kernel actual w.1
  rw [same] at uniq
  exact ⟨w.1,uniq,SHEUnified.ZoomBridge.original_family hg uniq,w.2.2.2⟩

theorem Selected.conclusions (s : Selected α γ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    BoundaryConclusions.{v} s.kernel α γ s.rho s.eigenfunction :=
  boundaries_of_paper ha hg (witness_in_universe ha hg s.witness)

theorem Selected.actual (s : Selected α γ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    Local17.Physical.actualLaw.{v} s.kernel α γ :=
  law_of_paper ha hg (witness_in_universe ha hg s.witness)

theorem Selected.equal_return (s : Selected α γ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (h : SomeReturn.{v} α γ η) : η = s.rho :=
  return_unique h (s.conclusions ha hg).uniformReturn

theorem Selected.equal_exponent (s t : Selected α γ)
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) : s.rho = t.rho :=
  t.equal_return ha hg (Selected.conclusions.{0} s ha hg).returns

end SHEUnified.BoundaryFive
