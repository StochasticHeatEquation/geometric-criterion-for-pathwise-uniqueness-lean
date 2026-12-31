import DS5GateMarkedWeak09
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

def restorePoint (s r : ℝ≥0) (x : ℝ) (i : Stable.Index) (p : Point) : Point :=
  (s+r*p.1,x+Real.sqrt r*p.2.1,Jump.markUnit i r*p.2.2)

theorem unit_pos (i : Stable.Index) (hr : 0 < r) : 0 < Jump.markUnit i r :=
  Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hr) _

theorem restored_in (s : ℝ≥0) (hr : 0 < r) (x : ℝ) (i : Stable.Index)
    (p : Point) (ht : 0 < p.1) (B : Set Point) :
    restorePoint s r x i p ∈ Shift.pushed s (Jump.rescale i r x ⁻¹' B) ↔ p ∈ B := by
  have hu := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hr)
  rw [pushed_iff]
  simp only [restorePoint,lt_add_iff_pos_right,mul_pos hr ht,true_and,mem_preimage,
    add_tsub_cancel_left,Jump.rescale,Prod.map_apply,mul_div_cancel_left₀ _ hr.ne',
    add_sub_cancel_left,mul_div_cancel_left₀ _ hu.ne',mul_div_cancel_left₀ _ (unit_pos i hr).ne',
    Prod.mk.eta]

theorem change_scale (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (z w : Ω) (p q : Point) (hp : 0 < p.1) (hq : 0 < q.1)
    (changed : D.N w + Measure.dirac (restorePoint s r x i p) =
      D.N z + Measure.dirac (restorePoint s r x i q)) :
    (normalizedMarks D s hr x).N w + Measure.dirac p =
      (normalizedMarks D s hr x).N z + Measure.dirac q := by
  rw [marked_N,marked_N]
  ext B mb
  let U := Shift.pushed s (Jump.rescale i r x ⁻¹' B)
  have mu : MeasurableSet U := Shift.pushed_meas _ (Jump.rescale_meas i r x mb)
  have eq := congrArg (fun V : Measure Point => V U) changed
  simp only [Measure.add_apply,Measure.dirac_apply' _ mu,indicator,
    show (restorePoint s r x i p ∈ U) = (p ∈ B) from propext (restored_in s hr x i p hp B),
    show (restorePoint s r x i q ∈ U) = (q ∈ B) from propext (restored_in s hr x i q hq B)] at eq
  simp only [Measure.add_apply,marked_read _ _ _ _ _ mb,Measure.dirac_apply' _ mb,indicator]
  exact eq

abbrev markTime (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x ε : ℝ) (z : Ω) :=
  s+r*τ (normalizedMarks D s hr x) (markBox i ε) z

def PhysicalChange (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x ε : ℝ) (θ : Ω → Ω) : Prop :=
  let J := normalizedMarks D s hr x
  let V := markBox i ε
  ∀ᵐ z ∂P, z ∈ branch J ε →
    D.N (θ z) + Measure.dirac (restorePoint s r x i (site J V z)) =
      D.N z + Measure.dirac (restorePoint s r x i (τ J V z,loc J V z,output J ε z))

theorem change_of_physical (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (he : 0 < ε) (sh : PhysicalChange D s hr x ε θ)
    (fix : ∀ᵐ z ∂P, z ∉ branch (normalizedMarks D s hr x) ε → θ z = z) :
    let J := normalizedMarks D s hr x
    let V := markBox i ε
    Change J θ (branch J ε) (τ J V) (loc J V) (old J V) (output J ε) := by
  intro J V
  filter_upwards [sh,fix,First.first_at J V] with z hz e h
  refine ⟨fun hn => by rw [e hn],?_⟩
  intro hc
  have ht := (h hc.1).2.1
  have hw := (Marks.raised_bounds i he (h hc.1).1.1.1.2.2 hc.2).2.2.1
  exact ⟨ht,(h hc.1).2.2.1,sub_pos.mp ((Marks.gap_pos i he).trans_le hw),
    change_scale D s hr x z (θ z) _ _ ht ht (hz hc)⟩

theorem normalized_clock (F : Filtration ℝ≥0 m) (s : ℝ≥0) (hr : 0 < r) (t : ℝ≥0) :
    Shift.filtration (τ:=fun _ => s/r) (at_stop (Local17.Zoom.changed F hr) (s/r)) t =
      F (s+r*t) := by
  rw [Shift.const]
  change F (r*(s/r+t)) = _
  rw [mul_add,mul_div_cancel₀ _ hr.ne']

theorem raise_of_physical (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (he : 0 < ε) (sh : PhysicalChange D s hr x ε θ)
    (fix : ∀ᵐ z ∂P, z ∉ branch (normalizedMarks D s hr x) ε → θ z = z)
    (mp : QuasiMeasurePreserving θ P P) (ca : ∀ t, Measurable[F t,F t] θ)
    (old : Past P F θ (branch (normalizedMarks D s hr x) ε) (markTime D s hr x ε)) :
    Raise (normalizedMarks D s hr x) ε θ := by
  refine ⟨mp,?_,?_,fix,change_of_physical D s hr x he sh fix⟩
  · intro t
    rw [normalized_clock]
    exact ca _
  intro t A hA
  rw [normalized_clock] at hA
  filter_upwards [old _ A hA] with z hz hc ht
  exact hz hc (add_lt_add_right (mul_lt_mul_of_pos_left ht hr) _)

#print axioms unit_pos
#print axioms restored_in
#print axioms change_scale
#print axioms change_of_physical
#print axioms normalized_clock
#print axioms raise_of_physical
end DS5.Gate09
