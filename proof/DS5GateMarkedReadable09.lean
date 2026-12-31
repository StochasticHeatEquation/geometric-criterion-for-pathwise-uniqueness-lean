import DS5GateMarkedConfig09
import DS5GateMarkedInc09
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

theorem original_readable (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (reg : Fixed i.val) (sol : MarkedPath D reg.scheme γ μ X u) :
    let k := powerIndex i.val γ
    Readable P (Shift.filtration (τ:=fun _ => s/r) (at_stop (Local17.Zoom.changed F hr) (s/r)))
      (fun z => focus r k x (X s z)) (scaledU s r k x u) := by
  intro k
  have hz := Dot03Bridge.ScaleScheme.marked hr x sol
  dsimp only at hz
  rw [zoom_interval (i:=i) reg hr] at hz
  have move := moved_readable (d:=.marked (Jump.scaledPRM D hr x))
    (b:=normalizedFixed (i:=i) reg hr _ _) hz (s/r)
  unfold Local17.Zoom.process at move
  simp only [mul_div_cancel₀ _ hr.ne'] at move
  exact move

open SHEUnified.Group19
theorem markGap_bound (a : Fixed i.val) (hn : 0 ≤ γ) (hl : γ ≤ 1)
    {s : ℝ≥0} {z : Ω} {y : ℝ}
    (h : u s z y ≤ u s (θ z) y) :
    |markGap a.A a.ξ γ u θ s z y| ≤ (gapDensity (fun t w => u t (θ w)) u s z y : ℝ)^γ := by
  by_cases hy : y ∈ a.A
  · have hle := NNReal.coe_le_coe.mpr h
    simp only [markGap,Edited.coeff,indicator_of_mem hy,sub_sub_sub_cancel_right,gapDensity,NNReal.coe_sub h]
    have h₀ := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hle)
      (add_nonneg (u s z y).coe_nonneg a.pos.le) hn hl
    rw [← add_assoc,sub_add_cancel] at h₀
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow
      (add_nonneg (u s z y).coe_nonneg a.pos.le) (add_le_add_left hle _) hn))]
    exact sub_le_iff_le_add.mpr h₀
  simp only [markGap,Edited.coeff,indicator_of_notMem hy,sub_zero,abs_zero]
  exact Real.rpow_nonneg (NNReal.coe_nonneg _) _

#print axioms original_readable
#print axioms markGap_bound
end DS5.Gate09
