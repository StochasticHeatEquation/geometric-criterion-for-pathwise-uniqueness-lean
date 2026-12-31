import Unified.Local20.Fixed
import Unified.Local20.RawClock
import Unified.Local20.StoppedComparison

/-! Fixed point for the original marked PRM, conditional only on reading
the weighted Hilbert output of a single step as a predictable field. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {b : Ω → Field} {S : Ω → Hilbert}

omit m in
theorem input_sub (b X Y : Ω → Field) :
    linearInput b (X-Y) = linearInput b X - linearInput b Y := by
  funext ω z
  exact mul_sub (b ω z) (X ω z) (Y ω z)

variable {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ Hilbert)
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem jump_fixed {a : Stable.Index} (D : Stable.MarkedPRM a P F)
    (hs : Integrable S P) (hb : Coefficient P (threshold a.val (stableCost a)) b)
    (pb : Tail.Pred F (readField b))
    (read : ∀ X, Tail.Pred F (readField X) → FiniteWeighted P 2 X →
      ∀ M, Tail.Jump e D (driver (linearInput b X)) 0 1 univ M →
        ∃ V, Tail.Pred F (readField V) ∧ (∀ᵐ ω ∂P, Measurable (V ω)) ∧ Mild P S M V) :
    ∃ X M, Tail.Pred F (readField X) ∧ FiniteWeighted P 2 X ∧
      Tail.Jump e D (driver (linearInput b X)) 0 1 univ M ∧ Mild P S M X := by
  refine carrier_fixed hs (fun X M => Tail.Jump e D (driver (linearInput b X)) 0 1 univ M)
    ?_ read ?_
  · intro X p hx
    obtain ⟨M,j,h⟩ := jump_half e D (linear_pred pb p) hb hx
    exact ⟨M,j,h.1⟩
  intro X Y p q hx hy M N j k
  have hd := finite_sub_pred p q hx hy
  have hB := (threshold_pos a.val (stableCost a)).le
  have f := linear_clock_finite a.property.1 a.property.2.le hB hb hx
  have g := linear_clock_finite a.property.1 a.property.2.le hB hb hy
  have h := linear_clock_finite a.property.1 a.property.2.le hB hb hd
  have hm : ∀ᵐ ω ∂P, Measurable (linearInput b (X-Y) ω) := by
    filter_upwards [hb.meas,hd.meas] with ω h1 h2 using h1.mul h2
  refine linear_half a.property.1 a.property.2.le hb hd ?_
    (((j.1 1).mono (F.le 1) le_rfl).sub ((k.1 1).mono (F.le 1) le_rfl))
  rw [input_sub] at h hm ⊢
  exact jump_sub_moment (linear_pred pb p) (linear_pred pb q) f g j k hm h

end Unified.Local20

#check Unified.Local20.jump_fixed
#print axioms Unified.Local20.input_sub
#print axioms Unified.Local20.jump_fixed
