import DS5GateMarkedZoom09
import Unified.CoupleJump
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
open Group17.StableArray (Sheet Address boxValue countArray asWindow exists_box startQ stopQ)

theorem fullArray_eq {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous]
    (D : MarkedPRM i P F) (J : MarkedPRM i P G) (same : ∀ᵐ z ∂P, D.N z = J.N z) :
    fullArray D .all =ᵐ[P] fullArray J .all := by
  have cnt (A : Window i) : D.count A =ᵐ[P] J.count A := by
    filter_upwards [D.version A,J.version A,same] with z hd hj hz
    rw [hz] at hd
    exact Nat.cast_injective (R:=ℝ≥0∞) (hd.symm.trans hj)
  have box (s t : ℝ≥0) (x y : ℝ) : boxValue D s t x y =ᵐ[P] boxValue J s t x y := by
    have comp := (exists_box D s t x y).choose_spec.isIntegral
    have mov := Couple.jump_integral_lift (D:=D) (E:=J) (MeasurePreserving.id P) cnt comp
    exact (mov.unique (exists_box J s t x y).choose_spec.isIntegral).mono fun z hz => hz t
  have h₁ := ae_all_iff.mpr fun j : Sheet .all =>
    box (startQ j.1) (stopQ j.1) j.1.2.1 j.1.2.2
  have h₂ := ae_all_iff.mpr fun j : Address .all => cnt (asWindow i j)
  filter_upwards [h₁,h₂] with z h k
  exact Prod.ext (funext h) (funext fun j => congrArg (fun n : ℕ => (n:ℝ)) (k j))

theorem marked_original_restart (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (reg : Fixed i.val) (sol : MarkedPath D reg.scheme γ μ X u)
    (rep : RepresentsFamily (MarkedLaw.{0} (α:=i)
      (normalizedFixed (i:=i) reg hr (powerIndex i.val γ) x).regular γ) ρ K f) :
    ∀ᵐ z ∂P, ∀ t, focus r (powerIndex i.val γ) x (X (s+r*t) z) =
      (f (focus r (powerIndex i.val γ) x (X s z),fullArray (markedAfter D s hr x) .all z)).val t := by
  have eq := fullArray_eq (normalizedMarks D s hr x) (markedAfter D s hr x)
    (ae_of_all _ (marked_N D s hr x))
  filter_upwards [eq,marked_zoom_restart D s hr x reg sol rep] with z he hz t
  rw [← he]
  exact hz t

#print axioms fullArray_eq
#print axioms marked_original_restart
end DS5.Gate09
