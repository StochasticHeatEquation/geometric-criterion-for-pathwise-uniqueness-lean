import Unified.Theory14.Code
import Mathlib.Probability.Moments.Covariance

open MeasureTheory ProbabilityTheory
noncomputable section
namespace Unified.Theory14

variable {M Ω : Type} [MeasurableSpace M] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Measure M} {d : ℕ}

/-- The two Laplace tests of a chain on a Poisson count code have
nonnegative covariance. There is no cutoff on the number of input points,
the number of accepted marks, or the cell counts. -/
theorem poisson_chain_covariance (E : Grid M η) (N : Ω → E.Code)
    (hc : ∀ t j, Measurable fun ω => (N ω).val t j)
    (hi : ∀ t, iIndepFun (fun j ω => (N ω).val t j) P)
    (law : ∀ t j, P.map (fun ω => (N ω).val t j) =
      poissonMeasure (η (E.cell t j)).toNNReal)
    (S : Scheme d M) (start : State d) {v : ℝ} (hv : 0 < v)
    (time : M → ℝ) (flow : ℝ → ℝ → State d →o State d)
    (points : E.Code → Set M) (V : E.Code → State d) (mv : Measurable V)
    {G : Set E.Code} (mg : MeasurableSet G) (hg : ∀ᵐ ω ∂P, N ω ∈ G)
    (loc : ∀ z ∈ G, ∀ t j, (points z ∩ E.cell t j).Finite)
    (support : ∀ z ∈ G, ∀ t j, 0 < z.val t j ↔ ∃ a ∈ points z, a ∈ E.cell t j)
    (simple : ∀ z ∈ G, Set.InjOn time (points z))
    (paths : ∀ z ∈ G, ∃ p : Path S start v time flow (points z), V z = p.state v)
    {l : ℝ} (hl : 0 < l) (x y : State d) :
    0 ≤ covariance (fun ω => test l x (V (N ω))) (fun ω => test l y (V (N ω))) P := by
  have hn : Measurable N := by
    have h : Measurable fun ω => (N ω).val :=
      measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr (hc t)
    exact h.subtype_mk
  have mem (z : State d) : MemLp (fun ω => test l z (V (N ω))) 2 P :=
    MemLp.of_bound ((measurable_test l z).comp (mv.comp hn)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => bound_test hl z (V (N ω)))
  rw [covariance_eq_sub (mem x) (mem y)]
  apply sub_nonneg.mpr
  exact poisson_chain E.cells hn hi law (fun p => E.insert (N p.1,p.2))
    (E.insert_meas.comp ((hn.comp measurable_fst).prodMk measurable_snd))
    (fun t j p h => E.insert_hit t j (N p.1,p.2) h)
    S start hv time flow points V mv mg hg loc support simple paths hl x y

#print axioms poisson_chain_covariance
end Unified.Theory14
