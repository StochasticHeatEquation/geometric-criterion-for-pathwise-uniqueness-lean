import Carry18

open MeasureTheory ProbabilityTheory Set Filter
open Gen Gen.Par CertSign
open scoped Topology ContDiff
noncomputable section
namespace L18Finite
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

variable (A : Suite)
def term (i : Fin 8) : ℝ → ℝ :=
  ![D A.S,D (D A.S),D A.B,A.J,D A.J,D (D A.J),D A.W,D (D A.W)] i

def canonical (i : Fin 8) (v : ℝ) : ℝ := (1-v)*dslope (term A i) 0 v

theorem canonical_zero (i : Fin 8) : canonical A i 0 = deriv (term A i) 0 := by
  simp [canonical]

theorem term_zero (i : Fin 8) : term A i 0 = 0 := by
  fin_cases i <;> simp [term,D,A.j0]

theorem term_smooth (i : Fin 8) : ContDiff ℝ ∞ (term A i) := by
  fin_cases i
  · exact Ds A.s
  · exact Ds (Ds A.s)
  · exact Ds A.hB
  · exact A.j
  · exact Ds A.j
  · exact Ds (Ds A.j)
  · exact Ds A.w
  · exact Ds (Ds A.w)

theorem canonical_ok : L29Shape.Quotients A.S A.B A.J A.W (canonical A) := by
  intro i
  have hc : Continuous (dslope (term A i) 0) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    by_cases h : v = 0
    · subst v
      exact continuousAt_dslope_same.mpr ((term_smooth A i).differentiable (by simp) 0)
    exact (continuousAt_dslope_of_ne h).mpr (term_smooth A i).continuous.continuousAt
  refine ⟨(continuous_const.sub continuous_id).mul hc,?_⟩
  intro v
  have e : v * dslope (term A i) 0 v = term A i v := by
    simpa only [sub_zero,smul_eq_mul,term_zero] using sub_smul_dslope (term A i) 0 v
  change v*((1-v)*dslope (term A i) 0 v) = (1-v)*term A i v
  rw [mul_left_comm,e]

theorem quotient_unique {q : Fin 8 → ℝ → ℝ}
    (hq : L29Shape.Quotients A.S A.B A.J A.W q) : q = canonical A := by
  funext i v
  have hc := canonical_ok A i
  have e (u : ℝ) (hu : u ≠ 0) : q i u = canonical A i u :=
    mul_left_cancel₀ hu (((hq i).2 u).trans (hc.2 u).symm)
  by_cases h : v = 0
  · subst v
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hq i).1.continuousAt.continuousWithinAt (s := {0}ᶜ))
      (hc.1.continuousAt.continuousWithinAt (s := {0}ᶜ)) ?_
    exact eventually_mem_nhdsWithin.mono fun u hu => e u hu
  exact e _ h

/-- The zero-totalized division and the continuous quotient can differ.
    This elementary witness is only about the representation of N. -/
theorem zero_example : N id 0 = 0 ∧ (17/25:ℝ)*(1-0)*dslope (id : ℝ → ℝ) 0 0 = 17/25 := by
  simp [N]

#print axioms canonical_ok
#print axioms quotient_unique
#print axioms zero_example
end L18Finite
