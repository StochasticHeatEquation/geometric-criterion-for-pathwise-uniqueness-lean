import Actual.PoissonSource

/-! Fixed V8, recovery R1. No solution or driver is an input.
The same completed marked source works for every horizon and cutoff. -/
open MeasureTheory Set ProbabilityTheory Unified.Stable SHEClosed.Actual.Tight
open scoped ENNReal NNReal
noncomputable section
namespace G04.Canonical

variable {α γ : ℝ}

def dualIndex (ha : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1)
    (hj : 1 < α * γ) : Index :=
  ⟨α * γ, hj, (mul_lt_of_lt_one_right (zero_lt_one.trans ha.1) hγ.2).trans_le ha.2⟩

/-- The original independent cloud, completed on the original outcome type.
The complete right-continuous filtration is the augmented history of its counts. -/
def driver (ha : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1)
    (hj : 1 < α * γ) :
    MarkedPRM (dualIndex ha hγ hj) (sourceLaw (dualIndex ha hγ hj))
      (sourceFiltration (dualIndex ha hγ hj)) :=
  madeDriver (dualIndex ha hγ hj)

theorem exists_driver (ha : 1 < α ∧ α ≤ 2) (hγ : 1 / α ≤ γ ∧ γ < 1)
    (hj : 1 < α * γ) :
    ∃ j : Index, j.val = α * γ ∧ IsProbabilityMeasure (sourceLaw j) ∧
      (sourceFiltration j).IsRightContinuous ∧ (sourceFiltration j).IsComplete (sourceLaw j) ∧
      ∃ D : MarkedPRM j (sourceLaw j) (sourceFiltration j),
        D.N = rain ∘ points j ∧
        (∀ A : Window j, D.count A = tally A ∘ points j) ∧
        (∀ t, Indep (sourceFiltration j t) (futureCounts D.count t) (sourceLaw j)) ∧
        (∀ A : Window j, sourceLaw j {ω | D.count A ω = 0} =
          ENNReal.ofReal (Real.exp (-(intensity j).real A.carrier))) := by
  let j := dualIndex ha hγ hj
  refine ⟨j, rfl, source_prob j, ?_, ?_, madeDriver j, rfl, fun _ => rfl,
    (madeDriver j).future, (madeDriver j).void_probability⟩
  · exact usual_rc (P := sourceLaw j) (recorded j)
  · exact usual_complete (P := sourceLaw j) (recorded j)

end G04.Canonical
