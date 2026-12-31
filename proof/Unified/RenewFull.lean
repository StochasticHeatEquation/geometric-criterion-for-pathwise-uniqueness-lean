import Unified.RenewEquation
import Unified.RenewJoint
import Unified.RenewRegular

/-! The entire random-start specification. At a deterministic nonzero initial
measure it is equivalent to the previously checked solution specifications.
The restarted initial state may be zero. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Gaussian Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0} {u : Paths.Field Ω} {X : Paths.Process Ω}
    {ξ : Ω → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} {γ α : ℝ} {a : Index}

theorem RandomPaths.deterministic (h : RandomPaths P F α (fun _ => μ) X u)
    (hf : Fixed X P) : Paths.PathData P F α μ X u :=
  ⟨h.adapted,h.initial,h.cadlag,h.gaussian,h.predictable,h.leftDensity,hf⟩

/-- Countability outside a null set suffices. -/
def EssentiallyCountable (P : Measure Ω) (τ : Ω → ℝ≥0) : Prop :=
  ∃ S : Set ℝ≥0, S.Countable ∧ ∀ᵐ ω ∂P, τ ω ∈ S

theorem essentiallyCountable (P : Measure Ω) (hc : (range τ).Countable) :
    EssentiallyCountable P τ := ⟨_,hc,.of_forall fun _ => mem_range_self _⟩

theorem Fixed.shift_ae (h : Fixed X P) (hm : Measurable τ)
    (hc : EssentiallyCountable P τ) : Fixed (path τ X) P := by
  obtain ⟨S,hs,ha⟩ := hc
  let σ := (τ ⁻¹' S).indicator τ
  have hm' : Measurable σ := hm.indicator (hm hs.measurableSet)
  have hc' : (range σ).Countable := by
    refine (hs.insert 0).mono ?_
    rintro _ ⟨ω,rfl⟩
    by_cases hh : τ ω ∈ S
    · rw [show σ ω = τ ω from indicator_of_mem (show ω ∈ τ ⁻¹' S from hh) τ]
      exact mem_insert_of_mem _ hh
    · rw [show σ ω = 0 from indicator_of_notMem (show ω ∉ τ ⁻¹' S from hh) τ]
      exact mem_insert _ _
  intro t ht
  obtain ⟨v,hv,he⟩ := h.shift_countable hm' hc' t ht
  refine ⟨v,hv,?_⟩
  filter_upwards [ha,he] with ω hw hh
  rwa [show σ ω = τ ω from indicator_of_mem (show ω ∈ τ ⁻¹' S from hw) τ] at hh

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {D : MarkedPRM a P F}

def WhiteStart (W : WhiteNoise P F) (γ : ℝ) (ξ : Ω → FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop :=
  WhiteEvolution W γ ξ X u ∧ Fixed X P

def JumpStart (D : MarkedPRM a P F) (γ : ℝ) (ξ : Ω → FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop :=
  JumpEvolution D γ ξ X u ∧ Fixed X P

theorem white_start_iff :
    Gaussian.Solution W γ μ X u ↔ μ ≠ 0 ∧ WhiteStart W γ (fun _ => μ) X u := by
  refine ⟨fun h => ⟨h.nonzero,white_of_solution h,h.paths.fixed⟩,?_⟩
  rintro ⟨hm,h,hf⟩
  refine ⟨h.admissible,hm,h.paths.deterministic hf,?_⟩
  intro f ht
  obtain ⟨hl,he⟩ := h.equation f ht
  exact ⟨he.exists.choose_spec.1,hl,he.mono fun _ hw => hw.2⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem jump_start_iff :
    Stable.LocalSolution D γ μ X u ↔ μ ≠ 0 ∧ JumpStart D γ (fun _ => μ) X u := by
  refine ⟨fun h => ⟨h.nonzero,jump_of_solution h,h.paths.fixed⟩,?_⟩
  rintro ⟨hm,h,hf⟩
  refine ⟨h.admissible,hm,h.paths.deterministic hf,?_⟩
  intro f ht
  obtain ⟨I,hi,he⟩ := h.equation f ht
  exact ⟨he.exists.choose_spec.1,I,hi,he.mono fun _ hw => hw.2⟩

variable (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

theorem WhiteStart.restart_ae (h : WhiteStart W γ ξ X u) (hc : EssentiallyCountable P τ) :
    WhiteStart (randomWhite W hτ) γ (state τ X) (path τ X) (density τ u) :=
  ⟨h.1.restart hτ,h.2.shift_ae ((initial_measurable hτ).mono ((filtration hτ).le _) le_rfl) hc⟩

theorem JumpStart.restart_ae (h : JumpStart D γ ξ X u) (hc : EssentiallyCountable P τ) :
    JumpStart (randomPRM D hτ) γ (state τ X) (path τ X) (density τ u) :=
  ⟨h.1.restart hτ,h.2.shift_ae ((initial_measurable hτ).mono ((filtration hτ).le _) le_rfl) hc⟩

theorem WhiteEvolution.restart_grid (h : WhiteEvolution W γ ξ X u)
    (hg : ∀ t : ℝ≥0, 0 < t → GridContainment P X τ t) :
    WhiteStart (randomWhite W hτ) γ (state τ X) (path τ X) (density τ u) :=
  ⟨h.restart hτ,h.paths.fixed_of_grid hτ hg⟩

theorem JumpEvolution.restart_grid (h : JumpEvolution D γ ξ X u)
    (hg : ∀ t : ℝ≥0, 0 < t → GridContainment P X τ t) :
    JumpStart (randomPRM D hτ) γ (state τ X) (path τ X) (density τ u) :=
  ⟨h.restart hτ,h.paths.fixed_of_grid hτ hg⟩

end Unified.Shift
