import R10Normalized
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


theorem active_charge (i : Stable.Index) {b : Strong.Fixed i.val}
    (ha : RootAux.Admissible i.val γ) {q K : ℝ} (hq : 1 < q) (hq' : q < i.val)
    (hK : 0 < K) (ht : h.toNNReal ≤ t) (hh : 0 < h) (x : ℝ) {ε : ℝ} (he : 0 < ε)
    {Y : Paths.Process (Sample i)} {v : Paths.Field (Sample i)}
    (sol : MarkedPath (driver i) b.scheme γ μ Y v)
    (V : Sample i → ℝ) (mv : Measurable[DS5.Config.F i (t-h.toNNReal)] V)
    (hi : Integrable V (probLaw i))
    (box : ∀ᵐ z ∂probLaw i, 0 < V z →
      focus h (powerIndex i.val γ) x (Y (t-h.toNNReal) z) ∈ Local18.box K) :
    let s := t-h.toNNReal
    let k := powerIndex i.val γ
    let ξ := b.ξ / h^k
    let J := normalizedMarks (driver i) s (Real.toNNReal_pos.mpr hh) x
    let u := scaledU s h.toNNReal k x (leftDensity Y)
    let S := Mass.marked J ε ξ γ u
    (∫⁻ z, (if 0 < V z then S z univ else 0)^q ∂probLaw i) < ∞ := by
  intro s k ξ J u S
  have hr := Real.toNNReal_pos.mpr hh
  have start : ∀ᵐ z ∂probLaw i, 0 < V z →
      focus h.toNNReal k x (Y s z) ∈ Local18.box K := by
    rw [Real.coe_toNNReal _ hh.le]
    exact box
  have key := marked_source_moment i (b:=b) ha hq hq' hK s hr x he sol V mv hi start
  have e : (h.toNNReal:ℝ)^(-k) * b.ξ = ξ := by
    rw [Real.coe_toNNReal _ hh.le,Real.rpow_neg hh.le,mul_comm,← div_eq_mul_inv]
  change (∫⁻ z, (ENNReal.ofReal (sourceSize (driver i) s hr x he V k ((h.toNNReal:ℝ)^(-k)*b.ξ) γ Y z))^q
      ∂probLaw i) < ∞ at key
  rw [e] at key
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) key
  filter_upwards [local_mass (driver i) ht hh x he V k ξ γ Y] with z hz
  rw [hz]
  by_cases m : 0 < V z
  · simp only [ite_eq_left m,S,Mass.marked,smul_apply,smul_eq_mul,measure_univ,mul_one]
    rfl
  simp [m]

end DotCM.Fields.R24
#check @DotCM.Fields.R24.active_charge
#print axioms DotCM.Fields.R24.active_charge
