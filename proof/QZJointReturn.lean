import QZL29
import LiteralShapeV19
import L14Increment.ActualGap

/-! The only certificate input below is one common finite record.
The shape, its two strict signs and the lifted exponent all use that record.
The same return exponent occurs in the supplied spectral witness and in both bounds. -/
noncomputable section
open MeasureTheory Set
namespace Unified.QuantZoom
open Local17.Physical (Law powerIndex orderedAlpha orderedKernel)
open SHEUnified.Group12 (PaperWitness)
universe v
variable {α γ j ρ : ℝ} {K : Law} {H : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}

theorem quantitative_return_of_joint
    (record : Nonempty L18Finite.JointRecord)
    (s : PaperWitness.{v} α γ K ρ H G) :
    (3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ < ρ) ∧
    (Real.sqrt (3/2)-1/2 ≤ powerIndex α γ → powerIndex α γ ≤ 3/4 →
      9*powerIndex α γ - 13/2 < ρ) := by
  apply quantitative_return_from_l29 s
  intro r
  exact L18Finite.original_shape record r.alpha r.top r.jlo r.jhi r.lo r.hi

/-- The original statement for an arbitrary supplied spectral witness.
Only the coordinate convention j = α γ is used in changing variables. -/
theorem quantitative_return_at_witness (record : Nonempty L18Finite.JointRecord)
    (ha : 1 < α) (_hu : α ≤ 2) (_hj : 1 ≤ j) (_hj' : j < 3*(α-1)/2)
    (w : PaperWitness.{v} α (j/α) K ρ H G) :
    let k := (3-α)/(2*(α-j))
    (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
    (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ) := by
  have hpos := zero_lt_one.trans ha
  have eq : α * (j/α) = j := mul_div_cancel₀ j hpos.ne'
  simpa only [powerIndex,eq] using quantitative_return_of_joint record w

/-- Apply the result to the actual kernel fixed by the driver. Retain
the rigidity and smoothing conclusions for the same exponent and function. -/
theorem strict_fixed_return (record : Nonempty L18Finite.JointRecord)
    (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1) :
    let K := orderedKernel.{v} i hg
    let k := powerIndex (orderedAlpha i) γ
    ∃ (ρ : ℝ) (H : FiniteMeasure ℝ → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} (orderedAlpha i) γ K ρ H G ∧
      SHEUnified.L14Increment.rigidData.{v} i hg ρ H ∧
      (∀ b ∈ Ioo (0:ℝ) 1, SHEUnified.ZoomBridge.Literal.PaperSmoothing K k b) ∧
      (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
      (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ) := by
  intro K k
  obtain ⟨r,F,E,w,rigid,smooth⟩ := SHEUnified.L14Increment.strict_fixed.{v} i hg
  exact ⟨r,F,E,w,rigid,smooth,quantitative_return_of_joint record w⟩

/-- The original independent variables are α and j. The inequalities
on those variables imply admissibility of γ = j / α, including j = 1. -/
theorem quantitative_return_original (record : Nonempty L18Finite.JointRecord)
    (ha : 1 < α) (hu : α ≤ 2) (hj : 1 ≤ j) (hj' : j < 3*(α-1)/2) :
    let k := (3-α)/(2*(α-j))
    ∃ (K : Law) (ρ : ℝ) (H : FiniteMeasure ℝ → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α (j/α) K ρ H G ∧
      (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
      (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ) := by
  obtain ⟨i,hi⟩ : ∃ i : Option Stable.Index, orderedAlpha i = α := by
    rcases hu.eq_or_lt with h | h
    · exact ⟨none,h.symm⟩
    exact ⟨some ⟨α,ha,h⟩,rfl⟩
  subst α
  have hpos : 0 < orderedAlpha i := zero_lt_one.trans ha
  have hg : 1/orderedAlpha i ≤ j/orderedAlpha i ∧ j/orderedAlpha i < 1 :=
    ⟨div_le_div_of_nonneg_right hj hpos.le, (div_lt_one hpos).2 (by linarith)⟩
  obtain ⟨r,F,E,w,_,_,b⟩ := strict_fixed_return.{v} record i hg
  have eq : orderedAlpha i * (j/orderedAlpha i) = j :=
    mul_div_cancel₀ j hpos.ne'
  refine ⟨_,r,F,E,w,?_⟩
  simpa only [powerIndex,eq] using b

/-- The full instance, including all original residual guards, supplies
the reduced record by forgetting two guards. No extra record is chosen. -/
theorem quantitative_return_of_instance (record : Nonempty L29Dual.JointRecord)
    (ha : 1 < α) (hu : α ≤ 2) (hj : 1 ≤ j) (hj' : j < 3*(α-1)/2) :
    let k := (3-α)/(2*(α-j))
    ∃ (K : Law) (ρ : ℝ) (H : FiniteMeasure ℝ → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α (j/α) K ρ H G ∧
      (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
      (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ) :=
  quantitative_return_original.{v} (record.map L18Finite.ofJoint) ha hu hj hj'

end Unified.QuantZoom
end
