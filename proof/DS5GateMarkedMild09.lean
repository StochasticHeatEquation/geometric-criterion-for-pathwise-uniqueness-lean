import DS5GateMarkedWeak09
import DS5GateMild09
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

theorem heat_mark_input (A : Mild.Source) :
    markedSlice (fun z s y => inner ℝ (Conv.test A) (Pair.heat 1 b s z y)) 0 1 univ =
      testedMark b (A.potential 1) := by
  funext z
  by_cases hs : z.2.1 ∈ Ioc (0:ℝ≥0) 1
  · simp only [testedMark,markedSlice,univ_inter,mem_preimage,indicator,ite_eq_left hs,
      Pair.heat,real_inner_smul_right,testedCoeff]
    rw [Conv.atom_pair A 1 _ _ hs.1,mul_comm (b _ _ _)]
  simp only [testedMark,markedSlice,univ_inter,indicator,mem_preimage,ite_eq_right hs]

def jumpHeat (S : Ω → FiniteMeasure (ℝ≥0 × ℝ)) (z : Ω) : Conv.Space :=
  ∫ q, Conv.atom 1 q.1 q.2 ∂(S z).toMeasure

theorem marked_mild (l : Shift.RandomPaths P F i.val g X u)
    (r : Shift.RandomPaths P F i.val g Y v)
    (hm : ∀ᵐ z ∂P, MemLp (realD (diff u v) z) 2 (slab 0 1))
    (p : Tail.Pred F b) (hf : ∀ᵐ z ∂P, Tail.clock i.val 0 1 b z ≠ ∞)
    (sm : Measurable (fun z => (S z).toMeasure))
    (sp : ∀ᵐ z ∂P, ∀ᵐ q ∂(S z).toMeasure, 0 < q.1)
    (weak : WeakSigned D b Y X S) :
    ∃ M, Tail.Jump Conv.basis D (Pair.heat 1 b) 0 1 univ M ∧
      ∀ᵐ z ∂P, realD (diff u v) z =ᵐ[Clock.spaceTime 1] (M 1 z + jumpHeat S z : Conv.Space) := by
  have ph := Pair.heat_pred p 1
  have fh := Pair.heat_fin (zero_lt_one.trans i.property.1) hf
  obtain ⟨M,j⟩ := Tail.jump_exists Conv.basis D ph MeasurableSet.univ fh
  obtain ⟨Q,op,read⟩ := stable_operator p hf sm r.cadlag l.cadlag weak
  have hi : ∀ᵐ z ∂P, Y 0 z = X 0 z :=
    (r.initial.and l.initial).mono fun _ hz => hz.1.trans hz.2.symm
  refine ⟨M,j,separate_one (k:=fun z => M 1 z + jumpHeat S z) hm ?_⟩
  intro A
  obtain ⟨hg,hd⟩ := op.spacetime r.cadlag l.cadlag hi A
  obtain ⟨I,hI,hJ⟩ := read _ hg
  have hx := j.scalarize ph MeasurableSet.univ fh (Conv.test A)
  rw [heat_mark_input] at hx
  filter_upwards [integrate_density r.cadlag l.cadlag (signed_left l r) hm A,hd,hJ,
    hI.unique hx,sp] with z hz hz' hj hu hs
  have e : (∫ s in Ioc (0:ℝ) 1, (pair (Y s.toNNReal z) (A.slice s) -
      pair (X s.toNNReal z) (A.slice s))) = Q (A.potential 1) z := by
    simpa only [NNReal.coe_one] using hz'.2
  rw [hz,e,hj,inner_add_right,jumpHeat,heat_dual (S z) hs A,hu 1]
  rfl

#print axioms heat_mark_input
#print axioms marked_mild
end DS5.Gate09
