import Unified.DotTakeover.BoxReturnProduction
import Unified.DotTakeover.BoxTailOriginal

/-!
V8 and frozen r2354, box-return-proof.
Statement 655b4402c6ff0ceeef49fe211d90f1725cfd5c2e34fe72f29912d67937207cc8
Proof     abbda7d827269df4873e8fdc23c5cf66055335776632765d0aef940fcf3233f0

The same F and ρ are used throughout. Only the indicated clauses of the
spectral proposition are consumed. The tail, the positive floor, and the
law of the physical transition are supplied by proofs.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical Unified.DotTakeover.BoxTail
open scoped Topology ENNReal NNReal
namespace Unified.DotTakeover.BoxReturnOriginal

universe v w
variable {K : Law} {α γ ρ : ℝ} {F : FM → ℝ}
set_option maxHeartbeats 1200000

/-- Recover the weighted least upper bound from the literal real supremum.
Boundedness is a consequence of the normalization. -/
theorem weighted_of_literal (nn : ∀ μ, 0 ≤ F μ) (norm : LiteralNorm F) :
    HasWeightedNorm Physical.V (fun x => F x.val) 1 := by
  let _ := inhabited_state
  let r := fun x : Physical.State => F x.val / wide x.val
  have eq : (⨆ x, r x) = 1 := norm
  have hb : BddAbove (range r) := by
    by_contra h
    have hz : (⨆ x, r x) = 0 := (csSup_of_not_bddAbove h).trans Real.sSup_empty
    exact one_ne_zero (eq.symm.trans hz)
  have hu := isLUB_ciSup hb
  rw [eq] at hu
  unfold HasWeightedNorm
  simpa only [r,weight_formula,wide,abs_of_nonneg (nn _)] using hu

/-- Read the original tail result at the same eigenfunction, with a separate
continuous extension on each bounded heat level. -/
theorem literal_inputs (a : actualLaw.{v} K α γ)
    (mf : Measurable F) (hz : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ)
    (norm : LiteralNorm F) (ext : LiteralExtension F)
    (eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ : FM, readQ K focus (powerIndex α γ) b F μ = b^ρ * F μ)
    (wider : Wider128 K (powerIndex α γ) ρ) :
    SpectralClauses K (powerIndex α γ) ρ F ∧ Tail F :=
  ⟨clauses_of_access a mf hz nn (weighted_of_literal nn norm) ext eigen wider,
    tail_input (box_eigenfunction_tail_original F hz nn norm ext)⟩

/-- The actual physical equations, including arbitrary deterministic restarts,
with no separate assumption of a law, a tail, a lower bound or integrability. -/
theorem box_return_proof {i : Option Stable.Index}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (mf : Measurable F) (hz : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ)
    (norm : LiteralNorm F) (ext : LiteralExtension F)
    (eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ : FM,
      readQ (orderedKernel.{0} i hg) focus (powerIndex (orderedAlpha i) γ) b F μ = b^ρ * F μ)
    (wider : Wider128 (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) ρ) :
    let Q := orderedKernel.{0} i hg
    let k := powerIndex (orderedAlpha i) γ
    SHEUnified.ZoomBridge.OriginalFamily.{w} Q (orderedAlpha i) γ ∧
    ∀ A : ℝ, 0 < A → (Kbox A).Nonempty → ∃ L cA : ℝ, 0 < L ∧ 0 < cA ∧
      ∀ b ∈ Ioc (0:ℝ) 1, cA * b^ρ ≤ sInf ((fun μ => readQ Q focus k b
        ((Kbox L).indicator fun _ => (1:ℝ)) μ) '' Kbox A) := by
  have a := ordered_actual.{0} (i := i) hg
  obtain ⟨s,t⟩ := literal_inputs a mf hz nn norm ext eigen wider
  exact ⟨SHEUnified.ZoomBridge.original_family hg
    (fun _ u => SHEUnified.ZoomAccess.actual_same u a),
    fun _ hA ne => box_return_of_tail a s t hA ne⟩

/-- The domain of the reciprocal box can equivalently be expressed without
division. This formulation excludes the spurious state introduced by 0⁻¹ = 0. -/
def reciprocalBox (A : ℝ) : Set FM :=
  {μ | 1 ≤ A * Physical.moment μ 1 ∧ Physical.moment μ 128 ≤ A}

theorem reciprocalBox_eq {A : ℝ} (hA : 0 < A) : reciprocalBox A = Kbox A := by
  ext μ
  simp only [reciprocalBox,Kbox,mem_ofPred_eq,← one_div,div_le_iff₀ hA,mul_comm A]

theorem reciprocalBox_pos {A : ℝ} (ne : (reciprocalBox A).Nonempty) : 0 < A := by
  obtain ⟨μ,hμ⟩ := ne
  exact pos_of_mul_pos_left (zero_lt_one.trans_le hμ.1) (z_nonneg μ)

/-- Every nonempty manuscript box, with one pair of constants for all b. -/
theorem box_return_nonempty {i : Option Stable.Index}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (mf : Measurable F) (hz : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ)
    (norm : LiteralNorm F) (ext : LiteralExtension F)
    (eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ : FM,
      readQ (orderedKernel.{0} i hg) focus (powerIndex (orderedAlpha i) γ) b F μ = b^ρ * F μ)
    (wider : Wider128 (orderedKernel.{0} i hg) (powerIndex (orderedAlpha i) γ) ρ) :
    ∀ A : ℝ, (reciprocalBox A).Nonempty → ∃ L cA : ℝ, 0 < L ∧ 0 < cA ∧
      ∀ b ∈ Ioc (0:ℝ) 1, cA * b^ρ ≤ sInf ((fun μ =>
        readQ (orderedKernel.{0} i hg) focus (powerIndex (orderedAlpha i) γ) b
          ((reciprocalBox L).indicator fun _ => (1:ℝ)) μ) '' reciprocalBox A) := by
  intro A ne
  have hA := reciprocalBox_pos ne
  rw [reciprocalBox_eq hA] at ne ⊢
  obtain ⟨L,c,hL,hc,h⟩ :=
    (box_return_proof.{0} hg mf hz nn norm ext eigen wider).2 A hA ne
  refine ⟨L,c,hL,hc,?_⟩
  rw [reciprocalBox_eq hL]
  exact h

end Unified.DotTakeover.BoxReturnOriginal
end
