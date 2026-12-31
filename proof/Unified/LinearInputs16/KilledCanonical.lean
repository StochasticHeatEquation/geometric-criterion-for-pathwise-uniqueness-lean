import Unified.LinearInputs16.KilledActual
import Unified.Theory10.KilledTest
import Unified.Theory07.Wiener

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace Unified.LinearInputs16
open Unified.Theory10

/-- The fixed canonical continuous-path Wiener probability already constructed
in Theory07; no auxiliary Brownian motion or path law is supplied as a premise. -/
abbrev canonicalWiener : Measure Traj := Unified.Theory07.Killing.Wiener

theorem canonicalWiener_brownian :
    IsBrownianReal (fun (t : ℝ≥0) (w : Traj) => w t) canonicalWiener :=
  Unified.Theory07.Killing.Wiener_brownian

def canonicalRows (V : Window) :
    Rows (V.pathDensity canonicalWiener canonicalWiener_brownian).heat :=
  pathRows V canonicalWiener canonicalWiener_brownian

theorem canonicalRows_dom (V : Window) :
    Unique.KernelDom (canonicalRows V) :=
  pathRows_dom V canonicalWiener canonicalWiener_brownian

theorem canonicalRows_transition (V : Window) (t s : ℝ≥0) (y : ℝ) (hs : s < t) :
    volume.withDensity (fun z => ‖(canonicalRows V).kernel (t,y) (s,z)‖ₑ) =
      V.trans canonicalWiener ((t:ℝ)-s,y) :=
  pathRows_transition V canonicalWiener canonicalWiener_brownian t s y hs

/-- The killed transition is supported on the given open domain, including
when the starting point is a single deterministic atom. -/
theorem canonical_trans_support (V : Window) (q : Lag) :
    ∀ᵐ z ∂(V.trans canonicalWiener q), z ∈ V.V := by
  have hn : V.trans canonicalWiener q V.Vᶜ = 0 := by
    rw [V.trans_eval canonicalWiener q V.opened.measurableSet.compl]
    have h : endpoint q ⁻¹' V.Vᶜ ∩ V.live q = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hw' : q.2 + w q.1.toNNReal ∈ V.V :=
        (V.live_iff q w).mp hw.2 q.1.toNNReal le_rfl
      exact hw.1 hw'
    rw [h,measure_empty]
  exact ae_iff.mpr hn

/-- On the physical domain, the test used by the stopped uniqueness proof
is precisely the previously defined killed-Wiener transition test,
including the S₀ identity. This does not assert an unproved identity
with an independently supplied analytic Dirichlet semigroup. -/
theorem canonicalRows_test (V : Window) (f : ℝ → ℝ)
    (t s : ℝ≥0) {y : ℝ} (hy : y ∈ V.V) :
    Unique.propTest V.V (canonicalRows V) f t s y =
      V.test canonicalWiener t f (s,y) := by
  rcases lt_trichotomy s t with h|h|h
  · rw [canonicalRows, pathRows_test V canonicalWiener canonicalWiener_brownian V.V
      V.opened.measurableSet f t s y h]
    rw [Window.test, if_neg h.ne, if_pos h]
    unfold Window.lag
    rw [Measure.restrict_eq_self_of_ae_mem (canonical_trans_support V ((t:ℝ)-s,y))]
  · subst s
    simp [Unique.propTest, Window.test, hy]
  · simp [Unique.propTest, Window.test, h.ne', h.not_gt]

end Unified.LinearInputs16

#print axioms Unified.LinearInputs16.canonicalWiener_brownian
#print axioms Unified.LinearInputs16.canonicalRows
#print axioms Unified.LinearInputs16.canonicalRows_dom
#print axioms Unified.LinearInputs16.canonicalRows_transition
#print axioms Unified.LinearInputs16.canonical_trans_support
#print axioms Unified.LinearInputs16.canonicalRows_test
