import CriticalSpectralV8
import L14Increment.Original
import Unified.L15Boundary.PaperSpectrum

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.V8Critical
open CriticalGeometry.DF5
open Unified.Local17.Physical (FM Law powerIndex actualLaw orderedAlpha orderedKernel)
open Unified.Local16.ClockRoot (Driver)
open Unified.Local16.RootAux (Admissible)
open Unified.Local17 Unified.JointTransport
open SHEUnified.Group12 (PaperWitness)
open SHEUnified

universe w z v q
set_option maxHeartbeats 2500000
set_option maxRecDepth 3400

variable {α γ k ρ σ : ℝ} {K : Law} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}

/-- An actual law on the small carrier represents all carrier universes.
This changes only the universe at which the existence theorem is read. -/
theorem lift_law (L : actualLaw.{0} K α γ) : actualLaw.{w} K α γ := by
  rcases L with ⟨hg,rfl,rfl,_⟩ | ⟨a,hg,rfl,rfl,_⟩
  · rw [← Theory15.white_universe.{w,0} hg]
    exact Physical.white_actual_law.{w} hg
  rw [← Theory15.jump_universe.{w,0} (b:=a) hg]
  exact Physical.jump_actual_law.{w} (a:=a) hg

/-- The version of L15's Power with the driver displayed explicitly. -/
theorem driven_to_power {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    [F.IsComplete P] {d : Driver P F α} {μ : FM} {X : Paths.Process Ω}
    {u : Paths.Field Ω} (s : Driven d γ μ X u) :
    BoundaryFive.Power P F α γ μ X u := by
  cases d with
  | white W => exact Or.inl ⟨W,rfl,s⟩
  | @marked a N => exact Or.inr ⟨a,N,rfl,s⟩

/-- The two-sided probe is for the same K, k and ρ as the eigenrelation. -/
theorem paper_probe (p : PaperWitness.{z} α γ K ρ Φ G) :
    ProbeBounds K (powerIndex α γ) ρ := by
  obtain ⟨c,C,hc,_,h⟩ := (BoundaryFive.spectrum_of_paper p).probe
  exact ⟨c,C,hc,h⟩

/-- The existential statement about a point-mass start in scaling.tex. -/
theorem paper_return (p : PaperWitness.{z} α γ K ρ Φ G) :
    ReturnExponent.{v} α γ ρ :=
  return_of_probe p.1 (paper_probe p)

theorem paper_return_iff (p : PaperWitness.{z} α γ K ρ Φ G) :
    ReturnExponent.{v} α γ σ ↔ σ = ρ :=
  ⟨fun r => identify p.1 r (paper_probe p), fun eq => eq.symm ▸ paper_return p⟩

/-- All open intervals on one event for each fixed time. The L15 statement
provides the result simultaneously for every continuous density version. -/
theorem paper_boundary (p : PaperWitness.{z} α γ K ρ Φ G) :
    BoundaryExponent.{q} α γ ρ := by
  intro μ hm S mS P pr F rc co d X u sol t ht
  have dlaw := BoundaryFive.power_kernel (lift_law p.1) (driven_to_power sol)
  have hd := BoundaryFive.local_dimension dlaw hm (NNReal.coe_pos.mpr ht)
    (BoundaryFive.spectrum_of_paper p)
  unfold BoundaryFive.LocalDimension at hd
  rw [Real.toNNReal_coe] at hd
  filter_upwards [hd] with ω hw
  obtain ⟨⟨g,cg,eg⟩,every⟩ := hw
  refine ⟨g,cg,eg,?_⟩
  intro I hI _ hhit
  have sets : {x | (g x : ℝ) = 0} = {x | g x = 0} := by
    ext x
    simp
  have dim := every g cg eg I hI
  rw [sets] at dim
  exact dim hhit

/-- Realize exactly the fields used by time integration at the same
eigenfunction. The bound at D = 256 * 402 comes from the width family. -/
theorem paper_integrated (p : PaperWitness.{z} α γ K ρ Φ G) :
    Integrated.{w} α γ ρ := by
  have sp := BoundaryFive.spectrum_of_paper p
  have law := p.1
  obtain ⟨_,_,_,common,_,_,agree,levels,_⟩ := p
  obtain ⟨hr,mf,_,dom,_,pos,eig,_⟩ := common
  refine integrated_from_levels law
    (Rigidity.spectral_of_actual_witness hr mf dom pos eig)
    (sp.wider (256*402) (by norm_num) (1/4) (by norm_num) (by norm_num)) ?_
  intro L _
  refine ⟨G,fun μ _ => agree μ,?_⟩
  intro s μ fin fm lev lm cv
  exact levels L (fun n => ⟨s n,fin n,lev n⟩) ⟨μ,fm,lm⟩ cv

end CriticalGeometry.V8Critical
