import Unified.Theory14.Atom
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14

/-- On an atom of a refinement, a point in fine cell j came from
the predecessor count vector. Inconsistent cylinder events have mass zero. -/
def CellEvidence (base added : ℝ) (total : ℕ) (rate : ℝ≥0) : Prop :=
  (base = 0 ∧ added = 0) ∨
  ∃ (n : ℕ) (r : Fin n → ℝ≥0) (s : Finset (Fin n)) (k : Fin n → ℕ),
    (∑ j ∈ s, k j) = total ∧ base = atom r k ∧
    added = ∑ j ∈ s, (r j : ℝ) / rate *
      (if k j = 0 then 0 else atom r (Function.update k j (k j - 1)))

theorem CellEvidence.density {p q : ℝ} {t : ℕ} {r : ℝ≥0} (h : CellEvidence p q t r) :
    q = (t : ℝ) / r * p := by
  rcases h with ⟨rfl,rfl⟩ | ⟨n,a,s,k,rfl,rfl,rfl⟩
  · simp
  · exact refined_size_bias _ _ _ _

variable {Z : Type*} [mz : MeasurableSpace Z]

/-- Extend the inserted law on a fixed count fibre from its generating
count cylinders to all measurable configuration events. Both measures
already include the restriction to their respective count atoms. -/
theorem cylinder_density (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (C : Set (Set Z)) (gen : mz = MeasurableSpace.generateFrom C)
    (pi : IsPiSystem C) (top : univ ∈ C)
    (t : ℕ) {r : ℝ≥0} (hr : 0 < r)
    (cells : ∀ B ∈ C, CellEvidence (μ.real B) (ν.real B) t r) :
    ν = ((t : ℝ≥0∞) / r) • μ := by
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  have eq (B : Set Z) (hB : B ∈ C) : ν B = (((t : ℝ≥0∞) / r) • μ) B := by
    rw [smul_apply, smul_eq_mul]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν B)
      (ENNReal.mul_ne_top (ENNReal.div_ne_top (by finiteness) hr0) (measure_ne_top μ B))).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.coe_toReal]
    exact (cells B hB).density
  exact ext_of_generate_finite C gen pi eq (eq _ top)

#print axioms cylinder_density
end Unified.Theory14
