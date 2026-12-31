import DS5GateS25Table09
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
open DS5.Box (actualMass)
open SHEUnified.R2
theorem jump_heat_atom (D : MarkedPRM i P F) (ε ξ γ : ℝ) (u : Paths.Field Ω) (z : Ω) :
    let W := markBox i ε
    jumpHeat (atomic D ε ξ γ u) z =
      (ENNReal.ofReal (actualMass D ε ξ γ u z)).toReal • Conv.atom 1 (τ D W z) (loc D W z) := by
  intro W
  change (∫ q, Conv.atom 1 q.1 q.2 ∂(ENNReal.ofReal (actualMass D ε ξ γ u z) •
    Measure.dirac (τ D W z,loc D W z))) = _
  rw [integral_smul_measure,integral_dirac]

theorem clock_inner : ∀ᵐ p ∂Clock.spaceTime 1, p.1 ∈ Ioo (0:ℝ) 1 := by
  rw [Clock.spaceTime,NNReal.coe_one,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)

theorem marked_inserted_input (D : MarkedPRM i P F) (ε ξ γ : ℝ)
    (hu : Paths.PredictableField F.predictable u) (z : Ω) :
    jumpHeat (atomic D ε ξ γ u) z =ᵐ[Clock.spaceTime 1]
      givenField (T:=1) none (fun _ => 0) (.inserted .empty (realInsertion D ε ξ γ hu)) z := by
  let V := markBox i ε
  let c := (ENNReal.ofReal (actualMass D ε ξ γ u z)).toReal
  have eq := jump_heat_atom D ε ξ γ u z
  rw [eq]
  have h : Clock.spaceTime 1 ≤ (volume : Measure (ℝ × ℝ)) := by
    rw [Conv.spaceTime_eq]; exact Measure.restrict_le_self
  filter_upwards [clock_inner,ae_mono h (Lp.coeFn_smul c (Conv.atom 1 (τ D V z) (loc D V z))),
    ae_mono h (Conv.atom_ae 1 (τ D V z) (loc D V z))] with p hp h1 h2
  change ((c • Conv.atom 1 (τ D V z) (loc D V z) : Conv.Space) : ℝ × ℝ → ℝ) p = _
  rw [h1,Pi.smul_apply,h2,smul_eq_mul]
  simp only [givenField,beforeInput,realInsertion,Finset.univ_unique,Finset.sum_singleton]
  by_cases hz : D.N z (markBox i ε).carrier = 0
  · have cz : c = 0 := by simp [c,actualMass,First.read,present,hz]
    simp [whenFirst,hz,cz,startKernel]
    exact fun h => False.elim ((WithTop.coe_lt_top p.1.toNNReal).asymm h)
  have lt : (τ D V z : ℝ) < p.1 ↔ τ D V z < p.1.toNNReal := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hp.1.le]
  have lt' : whenFirst (D.N z) (markBox i ε).carrier = (τ D V z : WithTop ℝ≥0) := by
    simp [whenFirst,hz,τ,V,site]
    rfl
  simp only [lt',WithTop.coe_lt_coe,NNReal.coe_one,lt,hp.2,and_true]
  simp [insertedKernel,startKernel,markLoad,integral_smul_measure,c,V,stableKernel]
  rfl

#print axioms jump_heat_atom
#print axioms clock_inner
#print axioms marked_inserted_input
end DS5.Gate09
