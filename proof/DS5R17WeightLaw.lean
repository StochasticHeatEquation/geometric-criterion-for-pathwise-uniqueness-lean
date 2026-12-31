import DS5R17Weighted

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Group06.Disjoint
open DS5.Success.V8 (pullMass)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.WhitePush
set_option maxHeartbeats 1400000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {t v : ℝ≥0} {D : Set Ω} {θ η : Ω → Ω}
    {Z : ℝ≥0 → Ω → ℝ}

theorem reverse_image (ht : Measurable θ) (he : Measurable η)
    (left : Function.LeftInverse η θ) (right : Function.LeftInverse θ η)
    {w : Ω → ℝ≥0∞} (mw : Measurable w) (pos : ∀ z, 0 < w z) (fin : ∀ z, w z < ∞)
    (law : P.map θ = P.withDensity w) :
    P.map η = P.withDensity (fun z => (w (θ z))⁻¹) := by
  have rev : (P.withDensity w).map η = P := by
    rw [← law,Measure.map_map he ht,show η ∘ θ = id from funext left,Measure.map_id]
  have inv : (P.withDensity w).withDensity (fun z => (w z)⁻¹) = P := by
    rw [← withDensity_mul P mw (show Measurable (fun z => (w z)⁻¹) from mw.inv)]
    have e : w * (fun z => (w z)⁻¹) = 1 := by
      ext z
      exact ENNReal.mul_inv_cancel (pos z).ne' (fin z).ne
    rw [e,withDensity_one]
  have e : (fun z => (w z)⁻¹) =ᵐ[P.withDensity w] (fun z => (w (θ z))⁻¹) ∘ η := by
    exact ae_of_all _ fun z => by rw [Function.comp_apply,right z]
  calc
    _ = ((P.withDensity w).withDensity (fun z => (w z)⁻¹)).map η := by rw [inv]
    _ = _ := by rw [DotCM.Mix.push_density he (show Measurable (fun z => (w (θ z))⁻¹) from (mw.comp ht).inv) e,rev]

def from_density
    (dst : MeasurableSet[F t] D) (go : Measurable θ) (back : Measurable η)
    (forward : ∀ r, Measurable[F r,F r] θ) (inverse : ∀ r, Measurable[F r,F r] η)
    (left : Function.LeftInverse η θ) (right : Function.LeftInverse θ η)
    (abs : QuasiMeasurePreserving η P P)
    {w : Ω → ℝ≥0∞} (past : Measurable[F t] w) (fin : ∀ z, w z < ∞)
    (law : P.map η = P.withDensity w)
    (cap : ∃ L : ℝ≥0, (P.restrict D).map η ≤ (L:ℝ≥0∞) • P) :
    Change P F t D θ η where
  dst := dst
  go := go
  back := back
  forward := forward
  inverse := inverse
  right := right
  abs := abs
  w := (θ ⁻¹' D).indicator w
  past := past.indicator (forward t dst)
  fin := fun z => by
    by_cases h : z ∈ θ ⁻¹' D
    · rw [indicator_of_mem h]; exact fin z
    · rw [indicator_of_notMem h]; exact ENNReal.zero_lt_top
  law := by
    have mD := go (F.le t _ dst)
    have pre : η ⁻¹' (θ ⁻¹' D) = D := by
      ext z
      change θ (η z) ∈ D ↔ z ∈ D
      rw [right z]
    have cut : (P.restrict D).map η = (P.map η).restrict (θ ⁻¹' D) := by
      rw [Measure.restrict_map back mD,pre]
    rw [cut,law,withDensity_indicator mD]
    ext U hU
    rw [Measure.restrict_apply hU,withDensity_apply _ (hU.inter mD),
      withDensity_apply _ hU,Measure.restrict_restrict hU]
  cap := cap

end DS5.WhitePush
