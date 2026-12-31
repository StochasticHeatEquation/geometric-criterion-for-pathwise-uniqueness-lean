import Mathlib.Analysis.InnerProductSpace.l2Space

namespace Unified.Tail

open TopologicalSpace

theorem basis_exists (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] :
    ∃ (s : Set E), s.Countable ∧ Nonempty (HilbertBasis s ℝ E) := by
  obtain ⟨s,b,hb⟩ := exists_hilbertBasis ℝ E
  refine ⟨s,?_,⟨b⟩⟩
  have hon := b.orthonormal
  rw [hb] at hon
  have : DiscreteTopology s := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    have he : ({x} : Set s) = {y : s | 0 < inner ℝ (x:E) (y:E)} := by
      ext y
      by_cases h : x = y
      · subst y
        simp [hon.1 x]
      · simp [hon.2 h, Ne.symm h]
    rw [he]
    exact isOpen_lt continuous_const (continuous_const.inner continuous_subtypeVal)
  exact separableSpace_iff_countable.mp inferInstance

end Unified.Tail
