import Unified.CoupleJumpCode
import Unified.MildShiftPRMJoint

/-! The joint count law does not depend on the probability space or the
filtration. The observation windows may overlap. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Stable Shift

variable {Ω Δ ι : Type*} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 d} {a : Index}
    (D : MarkedPRM a P F) (E : MarkedPRM a Q G)

private lemma finite_law [Fintype ι] (A : ι → Window a) :
    P.map (fun ω i => D.count (A i) ω) = Q.map (fun z i => E.count (A i) z) := by
  classical
  rw [Measure.map_congr (recover_count D A),Measure.map_congr (recover_count E A),
    ← Measure.map_map (show Measurable (recover (ι:=ι)) from .of_discrete)
      (measurable_pi_iff.mpr fun _ => D.measurable _),
    ← Measure.map_map (show Measurable (recover (ι:=ι)) from .of_discrete)
      (measurable_pi_iff.mpr fun _ => E.measurable _),
    (disjointCounts D _ (atom_disjoint A)).map_fun_eq_pi_map
      (fun _ => (D.measurable _).aemeasurable),
    (disjointCounts E _ (atom_disjoint A)).map_fun_eq_pi_map
      (fun _ => (E.measurable _).aemeasurable)]
  simp only [D.law,E.law]

theorem jumpCount_law (A : ι → Window a) :
    P.map (fun ω i => D.count (A i) ω) = Q.map (fun z i => E.count (A i) z) := by
  apply IsProjectiveLimit.unique (P := fun J : Finset ι =>
    P.map (fun ω (j : J) => D.count (A j.val) ω))
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict J)
      (show Measurable (fun ω i => D.count (A i) ω) from
        measurable_pi_iff.mpr fun _ => D.measurable _)]
    rfl
  · intro J
    rw [Measure.map_map (Finset.measurable_restrict J)
      (show Measurable (fun z i => E.count (A i) z) from
        measurable_pi_iff.mpr fun _ => E.measurable _)]
    exact finite_law E D (fun j : J => A j.val)

private lemma observe_law {S : Type*} [MeasurableSpace S] (A : ι → Window a)
    {g : (ι → ℕ) → S} (hg : Measurable g) :
    P.map (fun ω => g (fun i => D.count (A i) ω)) =
    Q.map (fun z => g (fun i => E.count (A i) z)) := by
  have h := congrArg (Measure.map g) (jumpCount_law D E A)
  rw [Measure.map_map hg (measurable_pi_iff.mpr fun _ => D.measurable _),
    Measure.map_map hg (measurable_pi_iff.mpr fun _ => E.measurable _)] at h
  exact h

theorem jumpCode_law : P.map (jumpCode D) = Q.map (jumpCode E) :=
  observe_law D E (jumpCell a) (g:=fun v i => (v i : ℝ))
    (measurable_pi_iff.mpr fun i =>
      (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_pi_apply i))

theorem jumpCode_count_law (A : Window a) :
    P.map (fun ω => (jumpCode D ω,D.count A ω)) =
    Q.map (fun z => (jumpCode E z,E.count A z)) := by
  let W : Option JumpIndex → Window a
    | none => A
    | some i => jumpCell a i
  let g := fun v : Option JumpIndex → ℕ => ((fun i => (v (some i) : ℝ)),v none)
  have hg : Measurable g :=
    (measurable_pi_iff.mpr fun i =>
      (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_pi_apply (some i))).prodMk
        (measurable_pi_apply none)
  exact observe_law D E W hg

end Unified.Couple
#print axioms Unified.Couple.jumpCount_law
#print axioms Unified.Couple.jumpCode_law
#print axioms Unified.Couple.jumpCode_count_law
