import Unified.Local20.PastJump
import Unified.Local20.PastRead
import Unified.Local20.JumpFixed

/-! Existence with the given marked noise on the original filtration.
The conclusion does not assert positivity. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {b : Ω → Field} {S : Ω → Hilbert}
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem jump_construct {a : Stable.Index} (D : Stable.MarkedPRM a P F)
    (h0 : Measurable[F 0] S) (hs : Integrable S P)
    (hb : Coefficient P (threshold a.val (stableCost a)) b)
    (pb : Tail.Pred F (readField b)) :
    ∃ X M, Tail.Pred F (readField X) ∧ FiniteWeighted P 2 X ∧
      Tail.Jump e D (driver (linearInput b X)) 0 1 univ M ∧ Mild P S M X := by
  apply jump_fixed e D hs hb pb
  intro X p hx M j
  have hf := linear_clock_finite a.property.1 a.property.2.le (threshold_pos _ _).le hb hx
  have h := Past.jump_obs h0 (linear_pred pb p) hf j
  exact ⟨Past.read (S + M 1), Past.read_pred h, ae_of_all _ (Past.read_meas h),
    ae_of_all _ (Past.read_rep (S + M 1))⟩

end Unified.Local20

#check Unified.Local20.jump_construct
#print axioms Unified.Local20.jump_construct
