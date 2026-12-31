import R10Active
/- Geometry declarations projected from the L09 R24 archive and DS5R16Cell.
   Namespaced separately to avoid the old production umbrella import. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open SHEUnified.Group22.PathReader (leftDensity)
open Unified.Stable
open SHEClosed.Actual.Tight.Series (MarkedPath)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DotCM.Fields.R24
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


theorem actual_marked_inputs (i : Stable.Index) {b : Strong.Fixed i.val}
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
    let J := normalizedMarks (driver i) s (Real.toNNReal_pos.mpr hh) x
    ∃ X : Paths.Process (Sample i),
      MarkedPath (driver i) b.scheme γ μ X (leftDensity X) ∧
      (∀ᵐ z ∂probLaw i, ∀ t, X t z = Y t z) ∧
      (∀ᵐ z ∂probLaw i, ∀ u : ℝ≥0, (X (s+h.toNNReal*u) z).toMeasure ≤
          (X (s+h.toNNReal*u) (shiftOne i t x ε h z)).toMeasure) ∧
      (∀ θ : Sample i → Sample i, originalSwap i t x ε h θ →
        ∀ᵐ z ∂probLaw i, (∀ t', X t' (θ z) = Y t' (θ z)) ∧
          ∀ u : ℝ≥0, (X (s+h.toNNReal*u) z).toMeasure ≤ (X (s+h.toNNReal*u) (θ z)).toMeasure) ∧
      let U := scaledU s h.toNNReal k x (leftDensity X)
      let S := Mass.marked J ε ξ γ U
      (∫⁻ z, (if 0 < V z then S z univ else 0)^q ∂probLaw i) < ∞ := by
  intro s k ξ J
  let D := driver i
  obtain ⟨ρ,hρ,K',hK',f,hf,_⟩ := marked_regular_input.{0} i b.regular ha
  let X := track (onInput f μ (Group17.StableArray.fullArray D .all))
  have hX : MarkedPath D b.scheme γ μ X (leftDensity X) :=
    realize_marked D μ (b:=b) ha hf
  have path : ∀ᵐ z ∂probLaw i, ∀ t, X t z = Y t z :=
    (marked_original_map (b:=b) sol hf).2
  refine ⟨X,hX,path,shiftOne_order i (b:=b) ha ht hh x he hX,?_,?_⟩
  · intro θ edit
    have hc : 1 < 1+ε := by linarith
    filter_upwards [switch_eq i ht hh x he edit,
      picked_ae D s (Real.toNNReal_pos.mpr hh) x hc path,
      switch_order i (b:=b) ha ht hh x he hX edit] with z e eq hz
    exact ⟨by rw [e]; exact eq,hz⟩
  apply active_charge i (b:=b) ha hq hq' hK ht hh x he hX V mv
    (integrable_weight mv bound)
  filter_upwards [box,path] with z h₀ hp hz
  rw [hp]
  exact h₀ hz

end DotCM.Fields.R24
#check @DotCM.Fields.R24.actual_marked_inputs
#print axioms DotCM.Fields.R24.actual_marked_inputs
