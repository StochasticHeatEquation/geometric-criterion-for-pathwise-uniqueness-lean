import DS5GateMarkedPhysical09
import DS5GateInverse09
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

def scaledX (s r : ℝ≥0) (k x : ℝ) (X : Paths.Process Ω) : Paths.Process Ω :=
  fun t z => focus r k x (X (s+r*t) z)
def scaledU (s r : ℝ≥0) (k x : ℝ) (u : Paths.Field Ω) : Paths.Field Ω :=
  fun t => Local17.Zoom.field r k x u (s/r+t)

theorem original_scaled (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (reg : Fixed i.val) (sol : MarkedPath D reg.scheme γ μ X u) :
    let k := powerIndex i.val γ
    MarkedRandom (normalizedMarks D s hr x) (normalizedFixed (i:=i) reg hr k x) γ
      (fun z => focus r k x (X s z)) (scaledX s r k x X) (scaledU s r k x u) := by
  intro k
  have hz := Dot03Bridge.ScaleScheme.marked hr x sol
  dsimp only at hz
  rw [zoom_interval (i:=i) reg hr] at hz
  have move := marked_evolution (b:=normalizedFixed (i:=i) reg hr _ _) hz (s/r)
  unfold Local17.Zoom.process at move
  simp only [mul_add,mul_div_cancel₀ _ hr.ne'] at move
  exact move

theorem physical_marked_weak (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (reg : Fixed i.val) (sol : MarkedPath D reg.scheme γ μ X u)
    (he : 0 < ε) (ha : spaceBox ⊆ (fun y => x+Real.sqrt r*y) ⁻¹' reg.A)
    (sh : PhysicalChange D s hr x ε θ)
    (fix : ∀ᵐ z ∂P, z ∉ branch (normalizedMarks D s hr x) ε → θ z = z)
    (mp : QuasiMeasurePreserving θ P P) (ca : ∀ t, Measurable[F t,F t] θ)
    (old : Past P F θ (branch (normalizedMarks D s hr x) ε) (markTime D s hr x ε)) :
    let k := powerIndex i.val γ
    let J := normalizedMarks D s hr x
    let a := normalizedFixed (i:=i) reg hr k x
    let Y := scaledX s r k x X
    let v := scaledU s r k x u
    WeakSigned J (markGap a.A a.ξ γ v θ) (fun t z => Y t (θ z)) Y (atomic J ε a.ξ γ v) :=
  marked_weak _ he ha (original_scaled D s hr x reg sol)
    (raise_of_physical D s hr x he sh fix mp ca old)

theorem physical_one_mark (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (he : 0 < ε) (sh : PhysicalChange D s hr x ε θ) :
    ∀ᵐ z ∂P, z ∈ branch (normalizedMarks D s hr x) ε → ∃ p p' : Point,
      p.2.2 ≤ (1+ε) * (r:ℝ) ^ (3/(2*i.val)) ∧
      p'.2.2 ≤ (1+ε) * (r:ℝ) ^ (3/(2*i.val)) ∧
      D.N (θ z) + Measure.dirac p = D.N z + Measure.dirac p' := by
  let J := normalizedMarks D s hr x
  let V := markBox i ε
  filter_upwards [sh,First.first_at J V] with z hz h hc
  have hb := (h hc.1).1.1.1.2.2
  have hk := (Marks.raised_bounds i he hb hc.2).1
  refine ⟨_,_,?_,?_,hz hc⟩
  · exact (mul_le_mul_of_nonneg_left hb.2 (unit_pos i hr).le).trans_eq (mul_comm ..)
  exact (mul_le_mul_of_nonneg_left hk.2 (unit_pos i hr).le).trans_eq (mul_comm ..)

omit [IsProbabilityMeasure P] in
theorem marked_restore (s : ℝ≥0) (hr : 0 < r) (k x : ℝ)
    {Z : Paths.Process Ω} (sp : ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0),
      scaledX s r k x X t (θ z) = scaledX s r k x X t z + Z t z) :
    ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), X (s+r*t) (θ z) =
      X (s+r*t) z + lift r k x (Z t z) := by
  filter_upwards [sp] with z hz t ht
  exact lift_difference (NNReal.coe_pos.mpr hr) rfl rfl (hz t ht)

#print axioms original_scaled
#print axioms physical_marked_weak
#print axioms physical_one_mark
#print axioms marked_restore
end DS5.Gate09
