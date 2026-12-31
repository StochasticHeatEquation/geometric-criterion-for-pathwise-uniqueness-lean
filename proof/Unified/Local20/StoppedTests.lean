import Unified.RenewMild
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Terminal observations after a finite stop. Joint laws are identities
for the given solutions, using the original shifted drivers. They are
not a uniqueness-in-law assertion for the equation. -/
open MeasureTheory Set Filter SheTheorem ProbabilityTheory
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Local20
open Unified.Mild Unified.Gaussian

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {τ : Ω → ℝ≥0}

def observeAt (τ : Ω → ℝ≥0) (X : Paths.Process Ω) (f : ℕ → ℝ →ᵇ ℝ) (ω : Ω) (n : ℕ) :=
  pair (X (τ ω + 1) ω) (f n)

def fromStart (τ : Ω → ℝ≥0) (X : Paths.Process Ω) (f : ℕ → ℝ →ᵇ ℝ)
    (J : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :=
  pair (X (τ ω) ω) (heat (f n) 1) + J n ω

structure TerminalTests (P : Measure Ω) (τ : Ω → ℝ≥0) (X : Paths.Process Ω)
    (f : ℕ → ℝ →ᵇ ℝ) (J : ℕ → Ω → ℝ) : Prop where
  measurable : Measurable (observeAt τ X f)
  identity : observeAt τ X f =ᵐ[P] fromStart τ X f J

/-- Jointly with any other measurable observation, including observations
of the other solution on the same filtration, on any restricted event. -/
theorem TerminalTests.law {f : ℕ → ℝ →ᵇ ℝ} {J : ℕ → Ω → ℝ}
    (h : TerminalTests P τ X f J) {E : Type*} [MeasurableSpace E]
    {Z : Ω → E} (hz : Measurable Z) (B : Set Ω) :
    AEMeasurable (fun ω => (Z ω, fromStart τ X f J ω)) (P.restrict B) ∧
    (P.restrict B).map (fun ω => (Z ω,observeAt τ X f ω)) =
      (P.restrict B).map (fun ω => (Z ω,fromStart τ X f J ω)) := by
  have he : (fun ω => (Z ω,observeAt τ X f ω)) =ᵐ[P.restrict B]
      fun ω => (Z ω,fromStart τ X f J ω) :=
    (ae_restrict_of_ae h.identity).mono fun ω hw => congrArg (Prod.mk (Z ω)) hw
  exact ⟨(hz.prodMk h.measurable).aemeasurable.congr he,Measure.map_congr he⟩

private theorem observe_meas (f : ℕ → ℝ →ᵇ ℝ)
    (hm : Measurable (fun ω => X (τ ω + 1) ω)) : Measurable (observeAt τ X f) := by
  let K : Kernel Ω ℝ := ⟨fun ω => (X (τ ω + 1) ω).toMeasure, measurable_subtypeVal.comp hm⟩
  exact measurable_pi_iff.mpr fun n =>
    ((f n).continuous.stronglyMeasurable.integral_kernel (κ := K)).measurable

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (f : ℕ → ℝ →ᵇ ℝ) (hf : ∀ n, Integrable (f n))

include hf in
theorem white_terminal_tests (h : Gaussian.Solution W γ μ X u) :
    ∃ J, TerminalTests P τ X f J ∧ ∀ n,
      ∃ (p : PredictableField (Shift.filtration hτ)
          (integrand γ (Shift.density τ u) (backward 1 1 (f n))))
        (l : LocallySquareIntegrable P
          (integrand γ (Shift.density τ u) (backward 1 1 (f n)))),
      J n = fun ω => Real.sqrt 2 * localIntegral (Shift.randomWhite W hτ) p l 1 ω := by
  have h' := (Shift.white_of_solution h).restart hτ
  choose p l he using fun n => h'.terminal 1 (f n) (hf n)
  refine ⟨fun n ω => Real.sqrt 2 * localIntegral (Shift.randomWhite W hτ) (p n) (l n) 1 ω,
    ⟨observe_meas f ((h'.paths.adapted 1).mono ((Shift.filtration hτ).le _) le_rfl),?_⟩,
    fun n => ⟨p n,l n,rfl⟩⟩
  filter_upwards [ae_all_iff.mpr he] with ω hw
  exact funext hw

include hf in
theorem jump_terminal_tests (h : Stable.LocalSolution D γ μ X u) :
    ∃ J, TerminalTests P τ X f J ∧ ∀ n,
      ∃ I, Stable.Compensated (Shift.randomPRM D hτ)
        (Stable.timeMarkField γ (Shift.density τ u) (backward 1 1 (f n))) I ∧ J n = I 1 := by
  have h' := (Shift.jump_of_solution h).restart hτ
  choose I hI he using fun n => h'.terminal 1 (f n) (hf n)
  refine ⟨fun n => I n 1,
    ⟨observe_meas f ((h'.paths.adapted 1).mono ((Shift.filtration hτ).le _) le_rfl),?_⟩,
    fun n => ⟨I n,hI n,rfl⟩⟩
  filter_upwards [ae_all_iff.mpr he] with ω hw
  exact funext hw

end Unified.Local20

#check Unified.Local20.white_terminal_tests
#check Unified.Local20.jump_terminal_tests
#print axioms Unified.Local20.white_terminal_tests
#print axioms Unified.Local20.jump_terminal_tests
#print axioms Unified.Local20.TerminalTests.law
