import Unified.Theory14.Driver

open MeasureTheory ProbabilityTheory Set Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14

variable {M Ω : Type} [MeasurableSpace M] [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {F : Filtration ℝ≥0 m} {d : ℕ}

/-- Test association on the original sample space. All count laws come
from the given driver. The realization hypothesis identifies the terminal
state and input counts, without making any assertion about their covariance. -/
theorem marked_covariance (D : MarkedPRM a P F) {e : M → Point} (he : MeasurableEmbedding e)
    (E : Grid M ((intensity a).comap e))
    (S : Scheme d M) (start : State d) {v : ℝ} (hv : 0 < v)
    (time : M → ℝ) (flow : ℝ → ℝ → State d →o State d)
    (points : E.Code → Set M) (V : E.Code → State d) (mv : Measurable V)
    (actual : Ω → State d) {G : Set E.Code} (mg : MeasurableSet G)
    (realize : ∀ᵐ ω ∂P, ∃ z ∈ G, (∀ t j, D.N ω (e '' E.cell t j) = (z.val t j : ℝ≥0∞)) ∧
      actual ω = V z)
    (loc : ∀ z ∈ G, ∀ t j, (points z ∩ E.cell t j).Finite)
    (support : ∀ z ∈ G, ∀ t j, 0 < z.val t j ↔ ∃ a ∈ points z, a ∈ E.cell t j)
    (simple : ∀ z ∈ G, InjOn time (points z))
    (paths : ∀ z ∈ G, ∃ p : Path S start v time flow (points z), V z = p.state v)
    {l : ℝ} (hl : 0 < l) (x y : State d) :
    0 ≤ covariance (fun ω => test l x (actual ω)) (fun ω => test l y (actual ω)) P := by
  obtain ⟨Z,hz,hrep,hi,law⟩ := Grid.marked_code D he E
  have eq : ∀ᵐ ω ∂P, Z ω ∈ G ∧ actual ω = V (Z ω) := by
    filter_upwards [hrep,realize] with ω hw h
    obtain ⟨z,hg,hk,ha⟩ := h
    have e : Z ω = z := by
      apply Subtype.ext
      funext t j
      exact_mod_cast (hw t j).symm.trans (hk t j)
    rwa [e, and_iff_right hg]
  have hc (t : ℕ) (j : Fin (E.dim t)) : Measurable fun ω => (Z ω).val t j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply t).comp (measurable_subtypeVal.comp hz))
  have h := poisson_chain_covariance E Z hc hi law S start hv time flow points V mv mg
    (eq.mono fun _ heq => heq.1) loc support simple paths hl x y
  have hmean (u : State d) : (∫ ω, test l u (actual ω) ∂P) = ∫ ω, test l u (V (Z ω)) ∂P :=
    integral_congr_ae (eq.mono fun _ heq => congrArg (test l u) heq.2)
  unfold covariance at h ⊢
  rw [hmean x, hmean y]
  refine h.trans_eq (integral_congr_ae ?_)
  filter_upwards [eq] with ω heq
  rw [heq.2]

/-- Product identity used to pass to the cell test at x+y. -/
theorem test_add (l : ℝ) (x y z : State d) :
    test l (x+y) z = test l x z * test l y z := by
  simp only [test, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib,
    mul_add, Real.exp_add]

#print axioms marked_covariance
#print axioms test_add
end Unified.Theory14
