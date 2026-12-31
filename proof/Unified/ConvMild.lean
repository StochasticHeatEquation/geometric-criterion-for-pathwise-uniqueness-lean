import Unified.ConvWhite
import Unified.ConvJump
import Unified.ConvRepresentation
import Unified.TailCountable

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {u : Paths.Field Ω} {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : SheTheorem.WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

open Classical in
noncomputable def indices := (Tail.basis_exists Space).choose
instance : Countable indices := (Tail.basis_exists Space).choose_spec.1.to_subtype
def basis : HilbertBasis indices ℝ Space := (Tail.basis_exists Space).choose_spec.2.some

theorem gaussian_mild (h : Gaussian.Solution W γ μ X u) (T : ℝ≥0) :
    ∃ M, Tail.Walsh W basis (integrand_pred h.paths.predictable T γ) (gaussian_clock h T) M ∧
      ∀ᵐ ω ∂P, Represents T μ u M ω := by
  obtain ⟨M,j⟩ := gaussian_exists h basis T
  exact ⟨M,j,represents h.paths (gaussian_pair h j)⟩

theorem stable_mild (h : Stable.LocalSolution D γ μ X u) (T : ℝ≥0) :
    ∃ M, Tail.Jump basis D (integrand T γ u) 0 T univ M ∧
      ∀ᵐ ω ∂P, Represents T μ u M ω := by
  obtain ⟨M,j⟩ := stable_exists h basis T
  exact ⟨M,j,represents h.paths (jump_pair h j)⟩

omit [IsProbabilityMeasure P] in
private theorem all_times (he : ∀ T, ∃ M, ∀ᵐ ω ∂P, Represents T μ u M ω) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, MemLp (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ))
      2 (Clock.spaceTime T) := by
  have hi : ∀ᵐ ω ∂P, ∀ n : ℕ, MemLp (field n u ω) 2 volume :=
    ae_all_iff.mpr fun n => (he n).choose_spec.mono fun _ hw => hw.1
  filter_upwards [hi] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt (T : ℝ)
  rw [spaceTime_eq]
  refine ((hw n).restrict _).ae_eq ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  apply indicator_of_mem
  exact ⟨hp.1, hp.2.trans (by simpa using hn.le)⟩

theorem gaussian_l2 (h : Gaussian.Solution W γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, MemLp (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ))
      2 (Clock.spaceTime T) :=
  all_times (μ := μ) fun T => (gaussian_mild h T).imp fun _ hm => hm.2

theorem stable_l2 (h : Stable.LocalSolution D γ μ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, MemLp (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ))
      2 (Clock.spaceTime T) :=
  all_times (μ := μ) fun T => (stable_mild h T).imp fun _ hm => hm.2
end Unified.Conv
