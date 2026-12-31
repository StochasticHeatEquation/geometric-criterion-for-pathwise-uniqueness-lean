import DS5GateMarkedReadable09
import DS5GateMarkedEnergy09
import DS5GateMarkedClock09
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

open SHEClosed.Actual (amplitude_pred)
structure JumpDiff (D : MarkedPRM i P F) (a : Fixed i.val) (γ ε : ℝ)
    (g : Ω → State) (X : Paths.Process Ω) (u : Paths.Field Ω) (θ : Ω → Ω) : Prop where
  l : Shift.RandomPaths P F i.val g X u
  r : Shift.RandomPaths P F i.val g (fun t w => X t (θ w)) (fun t w => u t (θ w))
  p : Tail.Pred F (markGap a.A a.ξ γ u θ)
  hf : ∀ᵐ z ∂P, Tail.clock i.val 0 1 (markGap a.A a.ξ γ u θ) z ≠ ∞
  weak : WeakSigned D (markGap a.A a.ξ γ u θ)
    (fun t w => X t (θ w)) X (atomic D ε a.ξ γ u)
  heat : ∃ M, Tail.Jump Conv.basis D (Pair.heat 1 (markGap a.A a.ξ γ u θ)) 0 1 univ M ∧
    ∀ᵐ z ∂P, realD (diff u (fun t w => u t (θ w))) z =ᵐ[Clock.spaceTime 1]
      (M 1 z + jumpHeat (atomic D ε a.ξ γ u) z : Conv.Space)
  mass : ∃ J, Compensated D
    (markedSlice (fun z s y => markGap a.A a.ξ γ u θ s z y) 0 1 univ) J ∧
    ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0),
      pair (X t (θ z)) (fun _ => 1) - pair (X t z) (fun _ => 1) =
        J t z + (atomic D ε a.ξ γ u z).toMeasure.real (Prod.fst ⁻¹' Ioc 0 t)

theorem same_marked (a : Fixed i.val) (sol : MarkedRandom D a γ g X u)
    (read : Readable P F g u) (he : 0 < ε) (ha : spaceBox ⊆ a.A) (sh : Raise D ε θ) :
    JumpDiff D a γ ε g X u θ := by
  have hn := (div_nonneg zero_le_one (zero_lt_one.trans i.property.1).le).trans sol.range.1
  have l := sol.data
  have r := shifted_random a sol sh
  have en := shifted_difference_energy read sh
  have p : Tail.Pred F (markGap a.A a.ξ γ u θ) := by
    rw [markGap_eq (i:=i) a hn]
    exact diff_pred (G:=F) (amplitude_pred a.scheme γ l.predictable)
      (amplitude_pred a.scheme γ r.predictable)
  have hf : ∀ᵐ z ∂P, Tail.clock i.val 0 1 (markGap a.A a.ξ γ u θ) z ≠ ∞ := by
    rw [markGap_eq (i:=i) a hn]
    exact markGap_clock a hn sol.range.2.le l.predictable r.predictable en
  have w := marked_weak a he ha sol sh
  refine ⟨l,r,p,hf,w,?_,marked_mass p hf w l.cadlag r.cadlag⟩
  exact marked_mild l r (by rw [slab_one]; exact en) p hf
    (Mass.marked_meas D ε a.ξ γ l.predictable) (shifted_positive D ε a.ξ γ u) w

theorem physical_jump_diff (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (reg : Fixed i.val) (sol : MarkedPath D reg.scheme γ μ X u)
    (he : 0 < ε) (ha : spaceBox ⊆ (fun y => x+Real.sqrt r*y) ⁻¹' reg.A)
    (sh : Raise (normalizedMarks D s hr x) ε θ) :
    let k := powerIndex i.val γ
    JumpDiff (normalizedMarks D s hr x) (normalizedFixed (i:=i) reg hr k x) γ ε
      (fun z => focus r k x (X s z)) (scaledX s r k x X) (scaledU s r k x u) θ :=
  same_marked _ (original_scaled D s hr x reg sol) (original_readable D s hr x reg sol)
    he ha sh

#print axioms same_marked
#print axioms physical_jump_diff
end DS5.Gate09
