import Unified.Laplace30.L11Actual
import Unified.Local16.StrongSharedKernel

/-! B106 supplies an actual terminal family for every start, on the
space of the given solution, including zero starts. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
set_option maxHeartbeats 1600000

def Regularization.regular {α : ℝ} (r : Regularization α) : G23.JointLaw.Regular α :=
  ⟨r.scheme,by unfold Regularization.scheme; intro h; cases h⟩

variable {α γ : ℝ} {Ω : Type u} [m : MeasurableSpace Ω] {Q : Measure Ω}
  [IsProbabilityMeasure Q] {F : Filtration ℝ≥0 m} [F.IsComplete Q] [F.IsRightContinuous]
  {r : Regularization α} {D : ClockRoot.Driver Q F α}

theorem all_starts_B106 (D : ClockRoot.Driver Q F α) (r : Regularization α)
    (ok : RootAux.Admissible α γ) (μ : State) :
    ∃ (X : Paths.Process Ω) (a : Paths.Field Ω),
      SchemePath D r.scheme γ μ X a ∧
      ∀ (Y : Paths.Process Ω) (b : Paths.Field Ω), SchemePath D r.scheme γ μ Y b →
        ∀ᵐ ω ∂Q, ∀ t, X t ω = Y t ω := by
  cases D with
  | white W =>
    obtain ⟨_,_,_,_,_,_,_,h⟩ := Strong.white_regular_input.{u} r.regular ok
    have g := (h W).2 μ
    exact ⟨_,_,g.1,fun _ _ hy => (g.2.2.2.1 hy).1⟩
  | @marked δ N =>
    obtain ⟨_,_,_,_,_,_,_,h⟩ := Strong.marked_regular_input.{u} δ r.regular ok
    have g := (h N).2 μ
    exact ⟨_,_,g.1,fun _ _ hy => (g.2.2.2.1 hy).1⟩

theorem terminal_family_B106 (D : ClockRoot.Driver Q F α) (r : Regularization α)
    (ok : RootAux.Admissible α γ) (T : ℝ≥0) :
    ∃ P : Terminal, SchemeTerminal.{u} r γ T P ∧
      ∀ μ X a, SchemePath D r.scheme γ μ X a → P μ = Q.map (X T) := by
  choose X a hs hu using all_starts_B106 D r ok
  refine ⟨fun μ => Q.map (X μ T),?_,?_⟩
  · intro μ
    exact ⟨Ω,m,Q,inferInstance,F,inferInstance,inferInstance,D,X μ,a μ,hs μ,rfl⟩
  · intro μ Y b hy
    exact Measure.map_congr ((hu μ Y b hy).mono fun _ h => h T)

def SmallAt (n : ℕ) (r : Regularization α) : Prop :=
  r.ξ ≤ cutoff n ∧ Icc (-(n:ℝ)) (n:ℝ) ⊆ r.D

theorem vanishing_small {q : ℕ → Regularization α} (h : ∀ n, SmallAt n (q n)) :
    Vanishing q := by
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds cutoff_limit
    (fun n => (q n).positive.le) (fun n => (h n).1),?_⟩
  intro E hE
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hE
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop M)] with n hn
  intro x hx
  have hx' := hM hx
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hx'
  exact (h n).2 (abs_le.mp (hx'.trans hn))

theorem uniform_small {T : ℝ≥0} (p : Regularization α → Terminal → Prop)
    (h : ∀ (r : ℕ → Regularization α) (P : ℕ → Terminal), Vanishing r →
      (∀ n, SchemeTerminal.{u} (r n) γ T (P n)) → ∀ᶠ n in atTop, p (r n) (P n)) :
    ∃ n : ℕ, ∀ r : Regularization α, SmallAt n r →
      ∀ P, SchemeTerminal.{u} r γ T P → p r P := by
  by_contra bad
  push Not at bad
  choose r hr P hs hb using bad
  obtain ⟨n,hn⟩ := (h r P (vanishing_small hr) hs).exists
  exact hb n hn

end Unified.Laplace30
