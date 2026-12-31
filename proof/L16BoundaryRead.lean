import SHEUnified.K4.BoundaryLocalTest
import Unified.Theory15.WeakPastDetectionBoxPaper
import Unified.Theory15.WeakPastDetectionRead
import MeasureInputs

/-! Work with the exact given limit. Only the event at the
terminal boundary is read on the completed preterminal sigma-field.
No measurability of the supplied limit as a random measure is required. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory15
universe v
local notation "FM" => FiniteMeasure ℝ
open SHEClosed.Joint

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {α γ T : ℝ}
    {Φ : FM → ℝ} {B : Ω → Measure ℝ} {ρ D θ β L : ℝ}

set_option maxHeartbeats 2600000
set_option maxRecDepth 1800

def completed_open_hits (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (T : ℝ) : Prop :=
  ∀ a b : ℝ, a < b →
    @NullMeasurableSet Ω (beforeTerminal F T)
      {w | (recoveredBoundary X T w ∩ Ioo a b).Nonempty}
      (P.trim (beforeTerminal_le F T))

theorem completed_open_hits_actual (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) : completed_open_hits P F X T :=
  fun a b _ => preterminal_recovered_completed sol ht a b

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem completed_hit_read (ht : 0 < T) (pre : completed_open_hits P F X T)
    (x r : ℝ) (hr : 0 < r) :
    AEStronglyMeasurable[⨆ n, dyadicInfo F ht n]
      ((ballHit (recoveredBoundary X T) x r).indicator (fun _ => (1:ℝ))) P := by
  rw [dyadicInfo_sup_eq F ht]
  let E := ballHit (recoveredBoundary X T) x r
  obtain ⟨A,hA,e⟩ := pre (x-r) (x+r) (by linarith)
  have eq : ∀ᵐ w ∂P, w ∈ E ↔ w ∈ A :=
    ae_of_ae_trim (beforeTerminal_le F T) (μ:=P) (P:=fun w => w ∈ E ↔ w ∈ A) e
  have mA : AEStronglyMeasurable[beforeTerminal F T]
      (A.indicator (fun _ => (1:ℝ))) P :=
    (stronglyMeasurable_const.indicator hA).aestronglyMeasurable
  apply mA.congr
  filter_upwards [eq] with w hw
  change w ∈ E ↔ w ∈ A at hw
  change A.indicator (fun _ => (1:ℝ)) w = E.indicator (fun _ => (1:ℝ)) w
  by_cases he : w ∈ E
  · rw [indicator_of_mem (hw.mp he),indicator_of_mem he]
  rw [indicator_of_notMem (mt hw.mpr he),indicator_of_notMem he]

theorem support_actual_transition (sol : BoundaryPower P F μ X u K α γ) :
    Local17.Physical.actualLaw.{v} K α γ ∧ backwardHeat P F X ∧
      ∀ t, Shift.Transition P F X t (K t) := by
  rcases sol with ⟨W,h,rfl,rfl⟩ | ⟨δ,N,h,rfl,rfl⟩
  · exact ⟨Local17.Physical.white_actual_law.{v} h.admissible,gaussianBackwardHeat h,
      (Local17.Zoom.start_of_weak h).state_transition⟩
  exact ⟨Local17.Physical.jump_actual_law.{v} (a:=δ) h.admissible,stableBackwardHeat h,
    (Local17.Zoom.Jump.start_of_local h).state_transition⟩

theorem support_actual_hit_law (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (pre : completed_open_hits P F X T) :
    hitLaw P F (unitHit K) X (scaling α γ) ht (recoveredBoundary X T) := by
  obtain ⟨path,left⟩ := weak_past_data sol ht
  obtain ⟨actual,_,tr⟩ := support_actual_transition sol
  have sc : zoomKernel K (scaling α γ) := Local17.Physical.actual_scaling actual
  exact ⟨completed_hit_read ht pre,(hitFromState path.adapted ht left tr sc
    (fun w => (Shift.recoveredProfile (X T.toNNReal w)).continuous)
    (weak_fixed_density sol ht)).2⟩

end Unified.Theory15
end

#check @Unified.Theory15.completed_open_hits
#print axioms Unified.Theory15.completed_open_hits
#check @Unified.Theory15.completed_open_hits_actual
#print axioms Unified.Theory15.completed_open_hits_actual
#check @Unified.Theory15.completed_hit_read
#print axioms Unified.Theory15.completed_hit_read
#check @Unified.Theory15.support_actual_transition
#print axioms Unified.Theory15.support_actual_transition
#check @Unified.Theory15.support_actual_hit_law
#print axioms Unified.Theory15.support_actual_hit_law
