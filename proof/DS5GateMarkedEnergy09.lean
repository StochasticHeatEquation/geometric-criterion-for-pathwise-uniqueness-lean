import DS5GateMarkedMild09
import DS5GateMarkedConfig09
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

open Unified.Local16.ClockRoot
omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem moved_mem (read : Readable P F g u) :
    ∀ᵐ z ∂P, MemLp (realField u z) 2 (Clock.spaceTime 1) := by
  have hm : Measurable (fun z => eLpNorm (realField u z) 2 (Clock.spaceTime 1)) := by
    simp_rw [norm_two read.pred]
    exact ((accrued_past read.pred 2 1).mono (F.le 1) le_rfl).pow_const _
  filter_upwards [ae_lt_top hm (read.finite 1)] with z hz
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr hz

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem shifted_difference_energy (read : Readable P F g u) (sh : Raise D ε θ) :
    ∀ᵐ z ∂P, MemLp (slice (diff u (fun t y => u t (θ y))) z) 2 (Clock.spaceTime 1) := by
  filter_upwards [moved_mem read,sh.map.ae (moved_mem read)] with z hz hy
  exact hy.sub hz

theorem shifted_random (a : Fixed i.val) (sol : MarkedRandom D a γ g X u)
    (sh : Raise D ε θ) :
    Shift.RandomPaths P F i.val g (fun t y => X t (θ y)) (fun t y => u t (θ y)) := by
  let := Stamp.state_polish
  have h := sol.data
  have init := unchanged_input (h.adapted 0) sh.past
    (sh.mark.mono fun _ h hx => (h.2 hx).1) sh.fixed
  refine ⟨fun t => (h.adapted t).comp (sh.causal t),?_,sh.map.ae h.cadlag,
    fun ha => sh.map.ae (h.gaussian ha),?_,?_⟩
  · filter_upwards [h.initial,init] with z hz hy using hy.trans hz
  · exact Measurable.comp h.predictable (Couple.pred_prod_lift sh.causal)
  exact (sh.map.prodMap (QuasiMeasurePreserving.id
      (volume.restrict (Ioi (0:ℝ))))).ae h.leftDensity

theorem shifted_positive (D : MarkedPRM i P F) (ε ξ γ : ℝ) (u : Paths.Field Ω) :
    ∀ᵐ z ∂P, ∀ᵐ q ∂(atomic D ε ξ γ u z).toMeasure, 0 < q.1 := by
  let V := markBox i ε
  filter_upwards [First.first_at D V] with z hz
  by_cases h : z ∈ present D V
  · change ∀ᵐ q ∂Mass.marked D ε ξ γ u z, 0 < q.1
    unfold Mass.marked
    apply Measure.ae_smul_measure
    rw [ae_dirac_iff]
    · exact (hz h).2.1
    change MeasurableSet (Prod.fst ⁻¹' Ioi (0:ℝ≥0) : Set (ℝ≥0 × ℝ))
    exact measurable_fst measurableSet_Ioi
  change ∀ᵐ q ∂Mass.marked D ε ξ γ u z, 0 < q.1
  change z ∉ present D (markBox i ε) at h
  simp [Mass.marked,Box.actualMass,First.read,h]

#print axioms moved_mem
#print axioms shifted_difference_energy
#print axioms shifted_random
#print axioms shifted_positive
end DS5.Gate09
