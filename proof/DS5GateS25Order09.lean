import DS5GateS25Free09
import DS5GateS25Horizon09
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


theorem edited_order (a : Fixed i.val) (sol : MarkedRandom D a γ g X u)
    (sh : Raise D ε θ) (h : JumpDiff D a γ ε g X u θ) :
    ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), (X t z).toMeasure ≤ (X t (θ z)).toMeasure := by
  have hn := (div_nonneg zero_le_one (zero_lt_one.trans i.property.1).le).trans sol.range.1
  apply jump_path_order a sol sh
  exact positive_horizon a hn sol.range.2.le D h.l.predictable h.r.predictable
    (realInsertion D ε a.ξ γ h.l.predictable) (marked_horizon a hn sol.range.2.le h)

theorem raw_order (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (reg : Fixed i.val) (sol : MarkedPath D reg.scheme γ μ X u)
    (he : 0 < ε) (ha : spaceBox ⊆ (fun y => x + Real.sqrt r * y) ⁻¹' reg.A)
    (sh : Raise (normalizedMarks D s hr x) ε θ) :
    ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0),
      (X (s+r*t) z).toMeasure ≤ (X (s+r*t) (θ z)).toMeasure := by
  have h := physical_jump_diff D s hr x reg sol he ha sh
  have ord := edited_order _ (original_scaled D s hr x reg sol) sh h
  have sp := (inc_jump h.l h.r ord).2.2.2
  filter_upwards [marked_restore s hr (powerIndex i.val γ) x (X:=X) (θ:=θ) sp] with z hz t ht
  rw [hz t ht]
  rw [FiniteMeasure.toMeasure_add]
  exact le_add_of_nonneg_right bot_le

open DS5.Config (probLaw driver)
theorem original_marked_order (i : Stable.Index) {t : ℝ≥0}
    (ht : h.toNNReal ≤ t) (hh : 0 < h) (x : ℝ) (he : 0 < ε) (reg : Fixed i.val)
    {Y : Paths.Process (Config.Sample i)} {v : Paths.Field (Config.Sample i)}
    (sol : MarkedPath (driver i) reg.scheme γ μ Y v)
    (ha : spaceBox ⊆ (fun y => x + Real.sqrt h * y) ⁻¹' reg.A) :
    let s := t - h.toNNReal
    let b := Push.upper i t x ε h he hh
    ∀ᵐ z ∂probLaw i, ∀ q ≤ (1:ℝ≥0),
      (Y (s+h.toNNReal*q) z).toMeasure ≤ (Y (s+h.toNNReal*q) (b.transform z)).toMeasure := by
  intro s b
  exact raw_order (driver i) s (Real.toNNReal_pos.mpr hh) x reg sol he
    (by simpa only [Real.coe_toNNReal _ hh.le] using ha) (actual_raise i ht hh x he)

#print axioms edited_order
#print axioms raw_order
#print axioms original_marked_order
end DS5.Gate09
