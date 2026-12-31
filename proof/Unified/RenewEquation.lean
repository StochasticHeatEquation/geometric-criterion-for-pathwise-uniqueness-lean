import Unified.RenewPaths
import Unified.RenewWhite
import Unified.RenewJump
import Unified.TimeRestart

/-! Tested dynamics from an arbitrary finite random measure. The fixed-time
continuous density clause is kept separate until it has been proved. -/
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Gaussian Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0} {u : Paths.Field Ω} {X : Paths.Process Ω}
    {ξ : Ω → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} {γ α : ℝ} {a : Index}

abbrev state (τ : Ω → ℝ≥0) (X : Paths.Process Ω) (ω : Ω) := X (τ ω) ω
abbrev path (τ : Ω → ℝ≥0) (X : Paths.Process Ω) (t : ℝ≥0) (ω : Ω) := X (τ ω+t) ω
abbrev density (τ : Ω → ℝ≥0) (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) := u (τ ω+t) ω

theorem RandomPaths.restart [SFinite P] [F.IsComplete P]
    (h : RandomPaths P F α ξ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    RandomPaths P (filtration hτ) α (state τ X) (path τ X) (density τ u) := by
  have hm := (Shift.initial_measurable hτ).mono ((filtration hτ).le _) le_rfl
  refine ⟨fun s => read_stopping (stopping hτ s) h.adapted h.cadlag,
    ae_of_all _ (fun ω => by simp [path,state]), ?_,?_,field hτ h.predictable,
      represents_shift hm h.cadlag h.leftDensity⟩
  · filter_upwards [h.cadlag] with ω hω using cadlag_shift hω (τ ω)
  · intro ha
    filter_upwards [h.gaussian ha] with ω hω using
      hω.comp (continuous_const.add continuous_id)

/-- The test is fixed before throwing away the exceptional event. -/
def Dynamics (P : Measure Ω) (ξ : Ω → FiniteMeasure ℝ) (X : Paths.Process Ω)
    (f : ℝ → ℝ) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, Integrable f (ξ ω : Measure ℝ) ∧ ∀ t : ℝ≥0,
    Integrable f (X t ω : Measure ℝ) ∧
    Integrable (deriv (deriv f)) (X t ω : Measure ℝ) ∧
    IntegrableOn (drift X f ω) (Ioc 0 (t : ℝ)) volume ∧
    pair (X t ω) f = pair (ξ ω) f + (1/2 : ℝ) * (∫ s in Ioc (0 : ℝ) (t : ℝ), drift X f ω s)
      + I t ω

theorem Dynamics.restart {f : ℝ → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    (h : Dynamics P ξ X f I) (τ : Ω → ℝ≥0)
    (hj : ∀ᵐ ω ∂P, ∀ t, J t ω = I (τ ω+t) ω - I (τ ω) ω) :
    Dynamics P (state τ X) (path τ X) f J := by
  filter_upwards [h,hj] with ω hw he
  obtain ⟨f0,_,h0,e0⟩ := hw.2 (τ ω)
  refine ⟨f0,fun t => ?_⟩
  obtain ⟨ft,dt,ht,et⟩ := hw.2 (τ ω+t)
  have hsub := ht.mono_set (Ioc_subset_Ioc_left (τ ω).val_nonneg)
  obtain ⟨hd,hd'⟩ := drift_shift τ X f ω t hsub
  have hu : Ioc (0:ℝ) (τ ω) ∪ Ioc (τ ω : ℝ) (↑(τ ω+t) : ℝ) = Ioc 0 (↑(τ ω+t) : ℝ) := by
    exact Ioc_union_Ioc_eq_Ioc (τ ω).val_nonneg (NNReal.coe_le_coe.mpr le_self_add)
  have hi := setIntegral_union (s:=Ioc (0:ℝ) (τ ω)) (t:=Ioc (τ ω:ℝ) (↑(τ ω+t) : ℝ))
    (disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1)) measurableSet_Ioc h0 hsub
  rw [hu] at hi
  refine ⟨ft,dt,hd,?_⟩
  unfold path state
  rw [et,e0,hi,hd',he]
  ring

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {D : MarkedPRM a P F}

structure WhiteEvolution (W : WhiteNoise P F) (γ : ℝ) (ξ : Ω → FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  admissible : 1 / (2:ℝ) ≤ γ ∧ γ < 1
  paths : RandomPaths P F 2 ξ X u
  equation : ∀ f, ∀ hf : IsTest f,
    let H := integrand γ u (fun p => f p.2)
    let hp : PredictableField F H :=
      predictable_integrand paths.predictable γ (hf.1.continuous.measurable.comp measurable_snd)
    ∃ hl : LocallySquareIntegrable P H,
      Dynamics P ξ X f (fun t ω => Real.sqrt 2 * localIntegral W hp hl t ω)

structure JumpEvolution (D : MarkedPRM a P F) (γ : ℝ) (ξ : Ω → FiniteMeasure ℝ)
    (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  admissible : 1 / a.val ≤ γ ∧ γ < 1
  paths : RandomPaths P F a.val ξ X u
  equation : ∀ f, IsTest f → ∃ I,
    Compensated D (fun z => markField γ u f z.1 z.2) I ∧ Dynamics P ξ X f I

theorem white_of_solution (h : Gaussian.Solution W γ μ X u) :
    WhiteEvolution W γ (fun _ => μ) X u := by
  have p := h.paths
  refine ⟨h.admissible,⟨p.adapted,p.initial,p.cadlag,p.gaussian,p.predictable,p.leftDensity⟩,?_⟩
  intro f hf
  obtain ⟨hi,hl,he⟩ := h.equation f hf
  exact ⟨hl,he.mono fun _ hw => ⟨hi,hw⟩⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem jump_of_solution (h : Stable.LocalSolution D γ μ X u) :
    JumpEvolution D γ (fun _ => μ) X u := by
  have p := h.paths
  refine ⟨h.admissible,⟨p.adapted,p.initial,p.cadlag,p.gaussian,p.predictable,p.leftDensity⟩,?_⟩
  intro f hf
  obtain ⟨hi,I,hI,he⟩ := h.equation f hf
  exact ⟨I,hI,he.mono fun _ hw => ⟨hi,hw⟩⟩

variable (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

theorem jump_shift {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated D g I) :
    Compensated (randomPRM D hτ) (shifted τ g) (fun t ω => I (τ ω+t) ω - I (τ ω) ω) :=
  compensated_shift hτ hi (fun _ => rfl)

theorem JumpEvolution.restart (h : JumpEvolution D γ ξ X u) :
    JumpEvolution (randomPRM D hτ) γ (state τ X) (path τ X) (density τ u) := by
  refine ⟨h.admissible,h.paths.restart hτ,?_⟩
  intro f hf
  obtain ⟨I,hi,he⟩ := h.equation f hf
  exact ⟨_,jump_shift hτ hi,he.restart τ (.of_forall fun _ _ => rfl)⟩

theorem white_dyn {f : ℝ → ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ}
    (hp : PredictableField F H) (hl : LocallySquareIntegrable P H)
    (h : Dynamics P ξ X f (fun t ω => Real.sqrt 2 * localIntegral W hp hl t ω)) :
    Dynamics P (state τ X) (path τ X) f (fun t ω => Real.sqrt 2 *
      localIntegral (randomWhite W hτ) (realField hτ hp) (local_shift τ hl) t ω) := by
  apply h.restart τ
  filter_upwards [walsh_shift W hτ hp hl] with ω hw t
  exact (congrArg (Real.sqrt 2 * ·) (hw t)).trans (mul_sub ..)

private theorem change_field {f : ℝ → ℝ} {H K : ℝ≥0 → Ω → ℝ → ℝ}
    (hp : PredictableField F H) (hl : LocallySquareIntegrable P H)
    (h : Dynamics P ξ X f (fun t ω => Real.sqrt 2 * localIntegral W hp hl t ω))
    (he : K = shiftH τ H) (hk : PredictableField (filtration hτ) K) :
    ∃ hl' : LocallySquareIntegrable P K,
      Dynamics P (state τ X) (path τ X) f
        (fun t ω => Real.sqrt 2 * localIntegral (randomWhite W hτ) hk hl' t ω) := by
  subst K
  exact ⟨local_shift τ hl,white_dyn hτ hp hl h⟩

theorem WhiteEvolution.restart (h : WhiteEvolution W γ ξ X u) :
    WhiteEvolution (randomWhite W hτ) γ (state τ X) (path τ X) (density τ u) := by
  refine ⟨h.admissible,h.paths.restart hτ,?_⟩
  intro f hf
  have hp : PredictableField F (integrand γ u (fun p => f p.2)) :=
    predictable_integrand h.paths.predictable γ (hf.1.continuous.measurable.comp measurable_snd)
  have hk : PredictableField (filtration hτ) (integrand γ (density τ u) (fun p => f p.2)) :=
    predictable_integrand (h.paths.restart hτ).predictable γ (hf.1.continuous.measurable.comp measurable_snd)
  obtain ⟨hl,he⟩ := h.equation f hf
  exact change_field (W := W) (f := f) (K:=integrand γ (density τ u) (fun p => f p.2)) hτ hp hl he rfl hk
end Unified.Shift
