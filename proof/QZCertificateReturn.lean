import QZL29
import L14Increment.ActualGap

/-! Quantitative return from the original certificate-shape conclusion.
The input is needed only on the parameter interval of that lemma. -/

noncomputable section
open MeasureTheory Set
namespace Unified.QuantZoom
open Local17.Physical (Law powerIndex orderedAlpha orderedKernel)
open SHEUnified.Group12 (PaperWitness)
universe v
variable {α j ρ : ℝ} {K : Law} {F : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}

/-- The five original polynomials suffice for any one given spectral witness. -/
theorem quantitative_return_polynomials_at_witness
    (ha : 1 < α)
    (shape : let k := (3-α)/(2*(α-j))
             Real.sqrt (3/2)-1/2 ≤ k → k < 1 → ∃ B : Polys, Shape α j k B)
    (w : PaperWitness.{v} α (j/α) K ρ F G) :
    let k := (3-α)/(2*(α-j))
    (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
    (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ) := by
  have e : α * (j/α) = j := mul_div_cancel₀ j (zero_lt_one.trans ha).ne'
  have h : ShapeInput α (j/α) := by
    unfold ShapeInput
    dsimp only
    rw [powerIndex,e]
    intro r
    exact shape r.lo r.hi
  simpa only [powerIndex,e] using quantitative_return_given_shape w h

/-- A fixed witness can be retained without any identification of eigenfunctions. -/
theorem quantitative_return_shape_at_witness
    (ha : 1 < α) (hu : α ≤ 2) (hj : 1 ≤ j) (ht : j < 3*(α-1)/2)
    (shape : let k := (3-α)/(2*(α-j))
             Real.sqrt (3/2)-1/2 ≤ k → k < 1 → L29Shape.ShapeStatement α j)
    (w : PaperWitness.{v} α (j/α) K ρ F G) :
    let k := (3-α)/(2*(α-j))
    (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
    (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ) := by
  refine quantitative_return_polynomials_at_witness ha ?_ w
  intro k lo hi
  exact physical_shape_of_l29 ⟨ha,hu,hj,ht,rfl,lo,hi⟩ (shape lo hi)

/-- Both inequalities for the actual strict witness from V62. -/
theorem quantitative_return_of_five_polynomials
    (ha : 1 < α) (hu : α ≤ 2) (hj : 1 ≤ j) (ht : j < 3*(α-1)/2)
    (shape : let k := (3-α)/(2*(α-j))
             Real.sqrt (3/2)-1/2 ≤ k → k < 1 → ∃ B : Polys, Shape α j k B) :
    let k := (3-α)/(2*(α-j))
    ∃ (K : Law) (ρ : ℝ) (F : FiniteMeasure ℝ → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α (j/α) K ρ F G ∧
      (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
      (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ) := by
  obtain ⟨i,e⟩ : ∃ i : Option Stable.Index, orderedAlpha i = α := by
    rcases hu.eq_or_lt with eq | lt
    · exact ⟨none,eq.symm⟩
    · exact ⟨some ⟨α,ha,lt⟩,rfl⟩
  subst α
  have hp := zero_lt_one.trans ha
  have hg : 1/orderedAlpha i ≤ j/orderedAlpha i ∧ j/orderedAlpha i < 1 :=
    ⟨div_le_div_of_nonneg_right hj hp.le, (div_lt_one hp).2 (by linarith)⟩
  obtain ⟨r,H,E,w,_,_⟩ := SHEUnified.L14Increment.strict_fixed.{v} i hg
  exact ⟨_,r,H,E,w,quantitative_return_polynomials_at_witness ha shape w⟩

/-- Application of the certificate-shape lemma with exactly its original range. -/
theorem quantitative_return_of_certificate_shape
    (ha : 1 < α) (hu : α ≤ 2) (hj : 1 ≤ j) (ht : j < 3*(α-1)/2)
    (shape : let k := (3-α)/(2*(α-j))
             Real.sqrt (3/2)-1/2 ≤ k → k < 1 → L29Shape.ShapeStatement α j) :
    let k := (3-α)/(2*(α-j))
    ∃ (K : Law) (ρ : ℝ) (F : FiniteMeasure ℝ → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α (j/α) K ρ F G ∧
      (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
      (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ) := by
  apply quantitative_return_of_five_polynomials.{v} ha hu hj ht
  intro k lo hi
  exact physical_shape_of_l29 ⟨ha,hu,hj,ht,rfl,lo,hi⟩ (shape lo hi)

end Unified.QuantZoom
end
