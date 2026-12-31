import DS5GateZoom09
import DS5GateInputs09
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

theorem pushed_iff (s : ℝ≥0) (B : Set Point) (p : Point) :
    p ∈ Shift.pushed s B ↔ s < p.1 ∧ (p.1-s,p.2) ∈ B := by
  constructor
  · rintro ⟨q,⟨hb,ht⟩,rfl⟩
    simpa only [Shift.translate,lt_add_iff_pos_right,add_tsub_cancel_left,Prod.mk.eta] using
      And.intro (show 0 < q.1 from ht) hb
  rintro ⟨ht,hb⟩
  exact ⟨(p.1-s,p.2),⟨hb,tsub_pos_of_lt ht⟩,
    by simp only [Shift.translate,add_tsub_cancel_of_le ht.le,Prod.mk.eta]⟩

theorem jump_window (s : ℝ≥0) (hr : 0 < r) (x : ℝ) (B : Set Point) (i : Stable.Index) :
    Jump.rescale i r x ⁻¹' Shift.pushed (s/r) B =
      Shift.pushed s (Jump.rescale i r x ⁻¹' B) := by
  ext ⟨t,y,z⟩
  simp only [mem_preimage,pushed_iff,Jump.rescale,Prod.map_apply,
    div_lt_div_iff_of_pos_right hr,← tsub_div]

abbrev normalizedMarks (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ) :=
  Shift.randomPRM (Jump.scaledPRM D hr x) (τ:=fun _ => s/r) (at_stop (Local17.Zoom.changed F hr) (s/r))

theorem marked_N (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ) (z : Ω) :
    (normalizedMarks D s hr x).N z = (markedAfter D s hr x).N z := by
  ext B mb
  change Shift.shiftedMeasure (Jump.scaledPRM D hr x) (s/r) z B = _
  rw [Shift.shiftedMeasure_eval _ _ _ mb,marked_read _ _ _ _ _ mb]
  change (D.N z).map (Jump.rescale i r x) (Shift.pushed (s/r) B) = _
  rw [Measure.map_apply (Jump.rescale_meas i r x) (Shift.pushed_meas _ mb),jump_window s hr]

def normalizedFixed (reg : Fixed i.val) (hr : 0 < r) (k x : ℝ) : Fixed i.val :=
  ⟨reg.ξ / (r:ℝ)^k,div_pos reg.pos (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hr) _),
    (fun y => x+Real.sqrt r*y) ⁻¹' reg.A,(domain i reg (NNReal.coe_pos.mpr hr) x).1,
    fun _ => (domain i reg (NNReal.coe_pos.mpr hr) x).2,fun he => by rw [reg.full he]; exact preimage_univ⟩

theorem zoom_interval (reg : Fixed i.val) (hr : 0 < r) (k x : ℝ) :
    Dot03Bridge.ScaleScheme.zoom hr k x reg.scheme = (normalizedFixed (i:=i) reg hr k x).scheme := by
  unfold normalizedFixed Fixed.scheme Dot03Bridge.ScaleScheme.zoom
  simp only [Dot03Bridge.ScaleScheme.shift hr,Dot03Bridge.ScaleScheme.pre]

theorem marked_zoom_restart (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (reg : Fixed i.val) (sol : MarkedPath D reg.scheme γ μ X u)
    (rep : RepresentsFamily (MarkedLaw.{0} (α:=i)
      (normalizedFixed (i:=i) reg hr (powerIndex i.val γ) x).regular γ) ρ K f) :
    ∀ᵐ z ∂P, ∀ t, focus r (powerIndex i.val γ) x (X (s+r*t) z) =
      (f (focus r (powerIndex i.val γ) x (X s z),fullArray (normalizedMarks D s hr x) .all z)).val t := by
  have hz := Dot03Bridge.ScaleScheme.marked hr x sol
  dsimp only at hz
  rw [zoom_interval (i:=i) reg hr] at hz
  have a := marked_restart_all (b:=normalizedFixed (i:=i) reg hr _ _) hz rep (s/r)
  filter_upwards [a,marked_record_shift (Jump.scaledPRM D hr x) (s/r)] with z h h' t
  rw [← h'] at h
  simpa only [process,mul_add,mul_div_cancel₀ _ hr.ne'] using h t

#print axioms pushed_iff
#print axioms jump_window
#print axioms marked_N
#print axioms zoom_interval
#print axioms marked_zoom_restart
end DS5.Gate09
