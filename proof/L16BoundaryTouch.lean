import SHEUnified.K4.BoundaryLocalTest
import Unified.Theory15.WeakPastDetectionBoxPaper
import Unified.Theory15.WeakPastDetectionRead
import MeasureInputs

/-! The dyadic local test is applied to the given limit B, including at
time zero. Its measurable version is used only for the limiting event.
The countable set of centres comes from the original box recurrence. -/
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


theorem support_test_on_subsequence (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w))
    (hL : 0 < L) (hb : 0 < β) (sb : β < 1)
    (dy : ∃ d : ℕ, 1 ≤ d ∧ β = (1/2:ℝ)^d) :
    Detection P (cuts F ht hb sb) (markedBox X (scaling α γ) T β L)
      T β (fun O => {w | 0 < B w O}) := by
  obtain ⟨c,hc,lower⟩ :=
    SHEUnified.K4.boundary_local_test sol ht hL hp hr mf dom low hθ reg wider eigen lim
  refine ⟨?_,⟨c,hc,?_⟩,?_⟩
  · intro l r _
    obtain ⟨V,hV,same⟩ :=
      SHEUnified.K4.dyadic_boundary_version (weak_past_data sol ht).1 ht mf dom lim
    have pre : (⨆ n, dyadicInfo F ht n) ≤ ⨆ j, cuts F ht hb sb j :=
      iSup_le fun n => past_le F ht hb sb (halfScaleRange ht n).1
    have ms := measurableSet_lt (measurable_const (a := (0:ℝ≥0∞)))
      ((Measure.measurable_coe (measurableSet_Ioo (a:=l) (b:=r))).comp (hV.1.mono pre le_rfl))
    have mV : AEStronglyMeasurable[⨆ j, cuts F ht hb sb j]
        (flag {w | 0 < V w (Ioo l r)}) P :=
      (stronglyMeasurable_const.indicator ms).aestronglyMeasurable
    apply mV.congr
    filter_upwards [same] with w ew
    simp only [flag,Set.indicator,Set.mem_ofPred_eq,ew]
  · intro j x
    obtain ⟨d,_,bd⟩ := dy
    have t := lower (d*j) x
    rw [pow_mul,← bd] at t
    rw [interval,radius_eq ht hb]
    exact t
  · intro U V sub w hw
    exact lt_of_lt_of_le hw (measure_mono sub)

theorem support_positive_on_hit (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      CriticalGeometry.realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w))
    {l a z r : ℝ} (la : l < a) (az : a ≤ z) (zr : z < r) :
    ∀ᵐ w ∂P, (recoveredBoundary X T w ∩ Icc a z).Nonempty → 0 < B w (Ioo l r) := by
  obtain ⟨b,hb,dy,M,hM,centres,count,_,_,visits⟩ :=
    boundary_box_recurrence_actual sol ht la az zr
  have detect := support_test_on_subsequence sol ht hp hr mf dom low hθ reg wider eigen
    lim hM hb.1 hb.2 dy
  have doneAt := detect.read ht hb.1 count (la.trans (az.trans_lt zr))
  filter_upwards [doneAt,visits] with w hw visits' hit
  apply hw
  apply (visits' hit).mono
  rintro j ⟨x,hx,sub,mark⟩
  refine ⟨x,hx,mark,?_⟩
  rw [interval,radius_eq ht hb.1]
  exact sub

end Unified.Theory15
end

#check @Unified.Theory15.support_test_on_subsequence
#print axioms Unified.Theory15.support_test_on_subsequence
#check @Unified.Theory15.support_positive_on_hit
#print axioms Unified.Theory15.support_positive_on_hit
