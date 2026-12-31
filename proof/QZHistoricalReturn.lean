import L18A28Historical
import QZCertificateReturn

/-! Quantitative return at the historical certificate and a single spectral witness. -/
noncomputable section
open MeasureTheory Set
namespace Unified.QuantZoom.Historical
open Local17.Physical (Law powerIndex orderedAlpha orderedKernel)
open SHEUnified.Group12 (PaperWitness)
universe v
variable {α γ j ρ : ℝ} {K : Law} {F : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}

/-- The very exponent of any supplied spectral witness, in the original coordinates. -/
theorem at_witness
    (ha : 1 < α) (hu : α ≤ 2) (hj : 1 ≤ j) (ht : j < 3*(α-1)/2)
    (w : PaperWitness.{v} α (j/α) K ρ F G) :
    let k := (3-α)/(2*(α-j))
    (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
    (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ) :=
  quantitative_return_shape_at_witness ha hu hj ht
    (L18Link19.Delivery.original_shape α j ha hu hj ht) w

/-- The closed original statement. The imported application of strict_fixed
uses the same witness for both bounds. -/
theorem quantitative_return_original
    (ha : 1 < α) (hu : α ≤ 2) (hj : 1 ≤ j) (ht : j < 3*(α-1)/2) :
    let k := (3-α)/(2*(α-j))
    ∃ (K : Law) (ρ : ℝ) (F : FiniteMeasure ℝ → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α (j/α) K ρ F G ∧
      (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
      (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ) :=
  quantitative_return_of_certificate_shape.{v} ha hu hj ht
    (L18Link19.Delivery.original_shape α j ha hu hj ht)

/-- In driver coordinates, keep the actual law, function and extension. -/
theorem paper (w : PaperWitness.{v} α γ K ρ F G) :
    (3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ < ρ) ∧
    (Real.sqrt (3/2)-1/2 ≤ powerIndex α γ → powerIndex α γ ≤ 3/4 →
      9*powerIndex α γ-13/2 < ρ) :=
  quantitative_return_from_l29 w (fun r =>
    L18Link19.Delivery.original_shape α (α*γ) r.alpha r.top r.jlo r.jhi r.lo r.hi)

/-- Apply the previous result to the unique driver chosen here. -/
theorem fixed (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    let K := orderedKernel.{v} i hg
    let k := powerIndex (orderedAlpha i) γ
    ∃ (ρ : ℝ) (F : FiniteMeasure ℝ → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} (orderedAlpha i) γ K ρ F G ∧
      SHEUnified.L14Increment.rigidData.{v} i hg ρ F ∧
      (∀ b ∈ Ioo (0:ℝ) 1, SHEUnified.ZoomBridge.Literal.PaperSmoothing K k b) ∧
      (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
      (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ) := by
  intro K k
  obtain ⟨r,H,E,w,rigid,sm⟩ := SHEUnified.L14Increment.strict_fixed.{v} i hg
  exact ⟨r,H,E,w,rigid,sm,paper w⟩

end Unified.QuantZoom.Historical
end

#check @L18Link19.Delivery.original_shape
#check @Unified.QuantZoom.Historical.at_witness
#check @Unified.QuantZoom.Historical.quantitative_return_original
#check @Unified.QuantZoom.Historical.paper
#check @Unified.QuantZoom.Historical.fixed
#print Unified.QuantZoom.Historical.quantitative_return_original
#print Unified.QuantZoom.Historical.at_witness
#print Unified.QuantZoom.Historical.paper
#print Unified.QuantZoom.Historical.fixed
#print Unified.QuantZoom.quantitative_return_of_certificate_shape
#print Unified.QuantZoom.quantitative_return_of_five_polynomials
#print axioms L18Link19.Delivery.original_shape
#print axioms Unified.QuantZoom.Historical.at_witness
#print axioms Unified.QuantZoom.Historical.quantitative_return_original
#print axioms Unified.QuantZoom.Historical.paper
#print axioms Unified.QuantZoom.Historical.fixed
