import R10Canonical
import DS5GateRows09
/- Direct L09 integration source. The isolated proof uses an exact projection of
   the switch definitions. This application to the full R24 graph awaits replay. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open SHEUnified.Group22.PathReader (leftDensity)
open Unified.Stable
open SHEClosed.Actual.Tight.Series (MarkedPath)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DotCM.Fields.L09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {γ ξ h : ℝ} {r : ℝ≥0} {i : Stable.Index}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : State}
open DS5
open DS5.Moments (markBox spaceBox timeBox amp amp_eq amp_bounds)
open DS5.First (loc site old present τ)
open scoped Classical
open DS5.Config (Sample probLaw driver)
variable {t : ℝ≥0} {x : ℝ}


theorem actual_upper (i : Stable.Index) (t : ℝ≥0) (x ε h : ℝ) (he : 0 < ε) (hh : 0 < h) :
    originalSwap i t x ε h (DS5.Push.upper i t x ε h he hh).transform := by
  let b := DS5.Push.upper i t x ε h he hh
  exact lifted_change i t x ε h (DS5.Trace.extend b.apply) b.replacement

theorem upper_order_and_source (i : Stable.Index) {b : Strong.Fixed i.val}
    (ha : RootAux.Admissible i.val γ) {q K : ℝ} (hq : 1 < q) (hq' : q < i.val)
    (hK : 0 < K) (ht : h.toNNReal ≤ t) (hh : 0 < h) (x : ℝ) {ε : ℝ} (he : 0 < ε)
    {Y : Paths.Process (Sample i)} {v : Paths.Field (Sample i)}
    (sol : MarkedPath (driver i) b.scheme γ μ Y v)
    (V : Sample i → ℝ) (mv : Measurable[DS5.Config.F i (t-h.toNNReal)] V)
    {C : ℝ} (bound : ∀ z, 0 ≤ V z ∧ V z ≤ C)
    (box : ∀ᵐ z ∂probLaw i, 0 < V z →
      focus h (powerIndex i.val γ) x (Y (t-h.toNNReal) z) ∈ Local18.box K) :

    let s := t-h.toNNReal
    let k := powerIndex i.val γ
    let ξ := b.ξ / h^k
    let J := DS5.Gate09.normalizedMarks (driver i) s (Real.toNNReal_pos.mpr hh) x
    let θ := (DS5.Push.upper i t x ε h he hh).transform
    (∀ᵐ z ∂probLaw i, ∀ u : ℝ≥0, (Y (s+h.toNNReal*u) z).toMeasure ≤
        (Y (s+h.toNNReal*u) (θ z)).toMeasure) ∧
    ∃ X : Paths.Process (Sample i),
      MarkedPath (driver i) b.scheme γ μ X (leftDensity X) ∧
      (∀ᵐ z ∂probLaw i, ∀ t, X t z = Y t z) ∧
      (∀ᵐ z ∂probLaw i, (∀ t', X t' (θ z) = Y t' (θ z)) ∧
        ∀ u : ℝ≥0, (X (s+h.toNNReal*u) z).toMeasure ≤ (X (s+h.toNNReal*u) (θ z)).toMeasure) ∧
      let U := DS5.Gate09.scaledU s h.toNNReal k x (leftDensity X)
      let S := Mass.marked J ε ξ γ U
      (∫⁻ z, (if 0 < V z then S z univ else 0)^q ∂probLaw i) < ∞ := by
  intro s k ξ J θ
  have edit := actual_upper i t x ε h he hh
  obtain ⟨X,hX,path,_,order,integral⟩ :=
    DotCM.Fields.R24.actual_marked_inputs i (b:=b) ha hq hq' hK ht hh x he sol V mv bound box
  exact ⟨switch_order i (b:=b) ha ht hh x he sol edit,X,hX,path,order θ edit,integral⟩

end DotCM.Fields.L09
#check @DotCM.Fields.L09.upper_order_and_source
#print axioms DotCM.Fields.L09.upper_order_and_source
