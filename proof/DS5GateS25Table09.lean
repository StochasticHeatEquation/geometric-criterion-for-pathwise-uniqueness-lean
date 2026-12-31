import DS5GateS25Known09
import DS5GateS25Coeff09
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable
open Group17.StableArray (fullArray futureArray)
open Group17.StableArray (startQ stopQ)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Accepted (marked_reg)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {γ ξ h : ℝ} {r : ℝ≥0} {i : Stable.Index}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : State} {ρ : Measure MarkedData} {K : Laws MarkedData}
    [IsMarkovKernel K] {f : Reader MarkedData} {g : Ω → State}

open Unified.Gaussian Unified.Mild SHEG14.SignedMild
open DS5
open DS5.Moments (markBox spaceBox timeBox amp amp_eq amp_bounds)
open DS5.Box (branch output)
open DS5.Edited (Change Past step impulse test regular_test)
open DS5.First (loc site old present τ)
open scoped Classical
variable {D : MarkedPRM i P F} {A : Set ℝ} {ε : ℝ} {θ : Ω → Ω}
    {C : Set Ω} {τ' : Ω → ℝ≥0}
open Unified.Theory15.AfterCut (slab)
open SHEUnified.Group11
open Unified.Theory10 Unified.Couple.Lip
open scoped RealInnerProductSpace
variable {v : Paths.Field Ω} {Y : Paths.Process Ω} {b : ℝ≥0 → Ω → ℝ → ℝ}
    {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

open DS5.First
open DS5.Box (actualMass valAt pred_val)

theorem first_amp_known (D : MarkedPRM i P F) (ε ξ γ : ℝ)
    (hu : Paths.PredictableField F.predictable u) :
    Measurable[(stopping D (markBox i ε)).measurableSpace] (actualMass D ε ξ γ u) := by
  let V := markBox i ε
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hv := pred_val i ε ξ γ hu
  have h : Measurable[(stopping D V).measurableSpace,
      F.predictable.prod (inferInstanceAs (MeasurableSpace (ℝ × ℝ)))]
      (fun z => ((τ D V z,z),(site D V z).2)) :=
    (first_clock_known D V).prodMk (first_site_known D V).snd
  exact (Measurable.comp hv h).indicator (first_present_known D V)

def markLoad (D : MarkedPRM i P F) (ε ξ γ : ℝ) (u : Paths.Field Ω) (z : Ω) : State :=
  ⟨ENNReal.ofReal (actualMass D ε ξ γ u z) • Measure.dirac (loc D (markBox i ε) z),
    ⟨by simp [ENNReal.ofReal_lt_top]⟩⟩

theorem first_mass_known (D : MarkedPRM i P F) (ε ξ γ : ℝ)
    (hu : Paths.PredictableField F.predictable u) :
    Measurable[(stopping D (markBox i ε)).measurableSpace] (markLoad D ε ξ γ u) := by
  have h := first_amp_known D ε ξ γ hu
  have locm := (first_site_known D (markBox i ε)).snd.fst
  have m1 : Measurable[(stopping D (markBox i ε)).measurableSpace]
      (fun z => (markLoad D ε ξ γ u z).toMeasure) := by
    apply Measure.measurable_of_measurable_coe
    intro E he
    change Measurable[(stopping D (markBox i ε)).measurableSpace]
      (fun z => (ENNReal.ofReal (actualMass D ε ξ γ u z) • Measure.dirac (loc D (markBox i ε) z)) E)
    simp only [smul_apply,smul_eq_mul,Measure.dirac_apply' _ he]
    exact h.ennreal_ofReal.mul ((measurable_const.indicator he).comp locm)
  exact m1.subtype_mk

def realInsertion (D : MarkedPRM i P F) (ε ξ γ : ℝ)
    (hu : Paths.PredictableField F.predictable u) : Inserts F 1 where
  time _ z := whenFirst (D.N z) (markBox i ε).carrier
  stop _ := stopping D (markBox i ε)
  mass _ := markLoad D ε ξ γ u
  known _ := first_mass_known D ε ξ γ hu

#print axioms first_amp_known
#print axioms first_mass_known
end DS5.Gate09
