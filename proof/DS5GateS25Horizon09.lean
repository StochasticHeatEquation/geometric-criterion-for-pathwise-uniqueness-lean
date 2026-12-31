import DS5GateS25Heat09
import Unified.Local20.CapPhysical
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

open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2
open Unified.Local20.Cap (map_box embedding embed)

theorem marked_horizon (a : Fixed i.val) (hn : 0 ≤ γ) (hl : γ ≤ 1)
    (h : JumpDiff D a γ ε g X u θ) :
    let v := fun t z => u t (θ z)
    HorizonFull D (stableHeat none) 1 univ (ratio25 a γ u v) (diff u v)
      (givenField (T:=1) none (fun _ => 0)
        (.inserted .empty (realInsertion D ε a.ξ γ h.l.predictable))) := by
  intro v
  obtain ⟨M,j,eq⟩ := h.heat
  have dom : Clock.spaceTime 1 ≤ (volume : Measure (ℝ × ℝ)) := by
    rw [Conv.spaceTime_eq]
    exact Measure.restrict_le_self
  refine ⟨diff_pred (G:=F) h.l.predictable h.r.predictable,?_,M,free_jump a hn hl j,?_⟩
  · filter_upwards [eq] with z hz
    have he : MemLp (realD (diff u v) z) 2 (Clock.spaceTime 1) :=
      ((Lp.memLp (M 1 z + jumpHeat (atomic D ε a.ξ γ u) z : Conv.Space)).mono_measure dom).ae_eq hz.symm
    rw [← map_box,embedding.memLp_map_measure_iff] at he
    simpa only [realD,Function.comp_def,embed,Prod.map,id_eq,Real.toNNReal_coe,vecTest] using! he
  filter_upwards [eq] with z hz
  filter_upwards [hz,ae_mono dom (Lp.coeFn_add (M 1 z) (jumpHeat (atomic D ε a.ξ γ u) z)),
    marked_inserted_input D ε a.ξ γ h.l.predictable z] with p hp ha hi
  change realD (diff u v) z p = _
  rw [hp,ha,Pi.add_apply,hi,add_comm]

#print axioms marked_horizon
end DS5.Gate09
