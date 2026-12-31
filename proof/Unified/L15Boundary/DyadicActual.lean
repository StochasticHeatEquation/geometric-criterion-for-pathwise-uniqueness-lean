import Unified.L15Boundary.BoundaryActual
import MPDyadicBoundary
import L16BoundarySupport

/-! L31 constructs the dyadic limit and L16 identifies its support.
All intervals and energies below refer to that very same random measure. -/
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

open Unified.DotTakeover
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω} {T : ℝ}

theorem physical_dyadic_mass (w : Group12.PaperWitness.{u} α γ K ρ Φ G)
    (sol : BoundarySolution P F K α γ μ X u) (hm : μ ≠ 0) (ht : 0 < T) :
    ∃ B : Ω → Measure ℝ, boundaryLimit P F Φ X (scaling α γ) ρ ht B ∧
      BoundaryMass P Φ X (scaling α γ) ρ T B := by
  have sp := spectrum_of_paper w
  obtain ⟨_,_,_,common,_⟩ := w
  obtain ⟨hr,mf,hz,dom,unit,_,eig,_⟩ := common
  have base : Theory15.BoundaryPower P F μ X u K α γ := sol
  obtain ⟨B,mb,_,lim,full⟩ :=
    MPDyadic.from_spectral base hr mf hz (fun ν => (dom ν).1) unit eig ht
  obtain ⟨D,θ,hθ,reg⟩ := sp.holder
  have support := Theory15.boundary_support_identification_actual (B := B) base ht
    sp.exponent.1 sp.exponent.2 sp.meas sp.dom sp.boxes hθ reg sp.wider sp.eigen full
  exact ⟨B,lim,boundary_mass_of_limit sol hm ht sp mb full (support.mono fun _ h => h.1)⟩

theorem physical_mass_all (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (w : Group12.PaperWitness.{u} α γ K ρ Φ G) :
    MassConclusion.{v} α γ ρ Φ := by
  have law : Local17.Physical.actualLaw.{v} K α γ :=
    law_of_paper ha hg (witness_in_universe ha hg w)
  intro S m P ip F rc fc μ X u hm sol T ht
  obtain ⟨B,_,out⟩ := physical_dyadic_mass w (power_kernel law sol) hm ht
  exact ⟨B,out⟩

theorem physical_boundary_conclusions (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (w : Group12.PaperWitness.{u} α γ K ρ Φ G) :
    BoundaryConclusions.{v} K α γ ρ Φ := by
  have law : Local17.Physical.actualLaw.{v} K α γ :=
    law_of_paper ha hg (witness_in_universe ha hg w)
  obtain ⟨hp,hu,_,_,ret,dim⟩ := dimension_of_spectrum law (spectrum_of_paper w)
  obtain ⟨C,c,hC,hc,kernel,path⟩ := boundary_covariance_original.{v,u} ha hg w
  exact ⟨⟨hp,hu⟩,some_return law ret,ret,boundary_hit_original ha hg w,
    ⟨C,c,hC,hc,kernel⟩,⟨C,c,hC,hc,path⟩,physical_mass_all ha hg w,dim⟩

end SHEUnified.BoundaryFive
