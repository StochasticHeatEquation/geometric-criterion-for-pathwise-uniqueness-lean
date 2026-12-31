import DS5GatePushChange09
import DS5GateWhiteRows09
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


theorem original_marked_equations (i : Stable.Index) (ht : h.toNNReal ≤ t) (hh : 0 < h)
    (x : ℝ) (he : 0 < ε) (reg : Fixed i.val)
    {Y : Paths.Process (Sample i)} {v : Paths.Field (Sample i)}
    (sol : MarkedPath (driver i) reg.scheme γ μ Y v)
    (ha : spaceBox ⊆ (fun y => x+Real.sqrt h*y) ⁻¹' reg.A) :
    let s := t-h.toNNReal
    let r := h.toNNReal
    let hr : 0 < r := Real.toNNReal_pos.mpr hh
    let J := normalizedMarks (driver i) s hr x
    let k := powerIndex i.val γ
    let b := Push.upper i t x ε h he hh
    JumpDiff J (normalizedFixed (i:=i) reg hr k x) γ ε (fun z => focus r k x (Y s z))
      (scaledX s r k x Y) (scaledU s r k x v) b.transform ∧
    (∀ᵐ z ∂probLaw i, z ∈ b.active ↔ z ∈ branch J ε) ∧
    (∀ᵐ z ∂probLaw i, z ∉ b.active → b.transform z = z) ∧
    QuasiMeasurePreserving b.transform (probLaw i) (probLaw i) := by
  intro s r hr J k b
  have pr := actual_raise i ht hh x he
  have act := physical_active i ht hh x he
  refine ⟨physical_jump_diff _ s hr x reg sol he ?_ pr,act,?_,pr.map⟩
  · simpa only [r,Real.coe_toNNReal _ hh.le] using ha
  filter_upwards [act,pr.fixed] with z hz hf hn
  exact hf (mt hz.mpr hn)

open SHEUnified.PairFive.Repair (Trial)

theorem active_ticket {Q H a K A d B p₀ k : ℝ} (i : Stable.Index)
    (hh : 0 < h) (hs : h ≤ 1/8) (he : 0 < ε)
    (p : Trial (probLaw i) (Config.F i) Q H a K A h)
    (Y : Paths.Process (Sample i)) (δ : Sample i → State)
    (hit : Ticket p Y (Push.upper i p.t p.x ε h he hh).transform δ (.marked (driver i)) k d B p₀) :
    let b := Push.upper i p.t p.x ε h he hh
    ∃ S : Set (Sample i), MeasurableSet[Config.F i p.t] S ∧ S ⊆ b.active ∧
      (∀ᵐ z ∂probLaw i, z ∈ S → z ∈ selected p Y b.transform δ (.marked (driver i)) k d B ∧ b.transform z ≠ z) ∧
      (∀ᵐ z ∂probLaw i, 0 < p.w z → p₀ ≤
        condExp (Config.F i (p.t-h.toNNReal)) (probLaw i) (Unified.DotTakeover.Zoom.flag S) z) := by
  intro b
  have ht : h.toNNReal ≤ p.t := by
    apply Real.toNNReal_le_iff_le_coe.mpr
    linarith [p.tx.1]
  have before : ∀ q ∈ (Push.cell i p.t p.x ε h hh).carrier, q.1 ≤ p.t := by
    intro q hq
    have hx : (q.1:ℝ) ≤ p.t-h+h/2 := hq.1.2
    exact NNReal.coe_le_coe.mp (by linarith)
  have m := b.active_meas before
  obtain ⟨E,me,sel,hg⟩ := hit
  refine ⟨E ∩ b.active,me.inter m,inter_subset_right,?_,?_⟩
  · filter_upwards [sel] with z hz hz' using hz hz'.1
  have same : Unified.DotTakeover.Zoom.flag (E ∩ b.active) =ᵐ[probLaw i] Unified.DotTakeover.Zoom.flag E := by
    filter_upwards [sel,physical_active i ht hh p.x he,(actual_raise i ht hh p.x he).fixed]
      with z hz ha hf
    by_cases hz' : z ∈ E
    · have hb : z ∈ b.active := ha.mpr (by
        by_contra hn
        exact (hz hz').2 (hf hn))
      simp [Unified.DotTakeover.Zoom.flag,hz',hb]
    simp [Unified.DotTakeover.Zoom.flag,hz']
  filter_upwards [hg,condExp_congr_ae (m:=Config.F i (p.t-h.toNNReal)) same] with z h₁ h₂ hw
  rw [h₂]
  exact h₁ hw

#print axioms original_marked_equations
#print axioms active_ticket
end DS5.Gate09
