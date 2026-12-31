import DS5GatePushGeometry09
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
open DS5.Push
open DS5.Config (Sample probLaw driver)
variable {t : ℝ≥0} {x : ℝ}


theorem read_point (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (z : Ω) (p : Point) (hp : 0 < p.1) :
    (normalizedMarks D s hr x).N z {p} = D.N z {restorePoint s r x i p} := by
  rw [marked_N,marked_read _ _ _ _ _ (measurableSet_singleton _),lift_single s hr x i p hp]

theorem physical_present (D : MarkedPRM i P F) (ht : h.toNNReal ≤ t) (hh : 0 < h)
    (x ε : ℝ) :
    present (normalizedMarks D (t-h.toNNReal) (Real.toNNReal_pos.mpr hh) x) (markBox i ε) =
      present D (Push.cell i t x ε h hh) := by
  ext z
  simp only [present,mem_setOf_eq,marked_N,marked_read _ _ _ _ _ (markBox i ε).measurable,
    lift_cell i ht hh x ε]

theorem physical_site (D : MarkedPRM i P F) (ht : h.toNNReal ≤ t) (hh : 0 < h)
    (x ε : ℝ) :
    let s := t-h.toNNReal
    let J := normalizedMarks D s (Real.toNNReal_pos.mpr hh) x
    let W := Push.cell i t x ε h hh
    ∀ᵐ z ∂P, z ∈ present D W →
      site D W z = restorePoint s h.toNNReal x i (site J (markBox i ε) z) := by
  intro s J W
  let V := markBox i ε
  have hr := Real.toNNReal_pos.mpr hh
  have box : Shift.pushed s (Jump.rescale i h.toNNReal x ⁻¹' V.carrier) = W.carrier :=
    lift_cell i ht hh x ε
  filter_upwards [First.samples D W,First.first_at J V] with z hd hj hz
  have hj' : z ∈ present J V := (physical_present D ht hh x ε).symm ▸ hz
  have hp := hj hj'
  let p := site J V z
  have mt := hp.2.1
  apply First.unique hd _ (First.selected hd hz)
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [← box]
    exact (restored_in s hr x i p mt _).mpr hp.1.1.1
  · rw [← read_point D s hr x z p mt]
    exact hp.1.1.2
  intro q hq
  have e := hq.1
  rw [← box,pushed_iff] at e
  let v := projectPoint s h.toNNReal x i q
  have mv : v ∈ V.carrier := e.2
  have tv : 0 < v.1 := div_pos (tsub_pos_of_lt e.1) hr
  have back : restorePoint s h.toNNReal x i v = q := back_project s hr x i q e.1.le
  have nz : J.N z {v} ≠ 0 := by
    rw [show J.N z {v} = _ from read_point D s hr x z v tv,back]
    exact hq.2
  have le := hp.1.2 v ⟨mv,nz⟩
  exact (add_le_add_right (mul_le_mul_of_nonneg_left le hr.le) s).trans_eq
    (congrArg Prod.fst back)

#print axioms read_point
#print axioms physical_present
#print axioms physical_site
end DS5.Gate09
