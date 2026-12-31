import Unified.Local16.StrongUnique
import Unified.RenewEquation

/- Restart of the same original equation with the current, possibly random,
state. No disintegration or regularity of its distribution is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Local16.Strong
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open Gaussian Stable
open Shift (RandomPaths Dynamics)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {ξ : Ω → FiniteMeasure ℝ} {γ : ℝ} {δ : Index}

structure WhiteRandom (W : WhiteNoise P F) (b : Fixed 2) (γ : ℝ)
    (ξ : Ω → FiniteMeasure ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  range : 1/(2:ℝ) ≤ γ ∧ γ < 1
  data : RandomPaths P F 2 ξ X u
  equation : ∀ f, ∀ hf : IsTest f,
    let H := integrand 1 (amplitude b.scheme γ u) (fun p => f p.2)
    let hp : PredictableField F H :=
      predictable_integrand (amplitude_pred b.scheme γ data.predictable)
        1 (hf.1.continuous.measurable.comp measurable_snd)
    ∃ hl : LocallySquareIntegrable P H,
      Dynamics P ξ X f (fun t w => Real.sqrt 2 * localIntegral W hp hl t w)

structure MarkedRandom (D : MarkedPRM δ P F) (b : Fixed δ.val) (γ : ℝ)
    (ξ : Ω → FiniteMeasure ℝ) (X : Paths.Process Ω) (u : Paths.Field Ω) : Prop where
  range : 1/δ.val ≤ γ ∧ γ < 1
  data : RandomPaths P F δ.val ξ X u
  equation : ∀ f, IsTest f → ∃ I,
    Compensated D (fun z => markField 1 (amplitude b.scheme γ u) f z.1 z.2) I ∧
      Dynamics P ξ X f I

theorem white_random {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u) : WhiteRandom W b γ (fun _ => μ) X u := by
  have p := x.data
  refine ⟨x.range,⟨p.adapted,p.initial,p.cadlag,p.gaussian,p.predictable,p.leftDensity⟩,?_⟩
  intro f hf
  obtain ⟨hi,hl,he⟩ := x.equation f hf
  exact ⟨hl,he.mono fun _ hw => ⟨hi,hw⟩⟩

theorem marked_random {D : MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u) : MarkedRandom D b γ (fun _ => μ) X u := by
  have p := x.data
  refine ⟨x.range,⟨p.adapted,p.initial,p.cadlag,p.gaussian,p.predictable,p.leftDensity⟩,?_⟩
  intro f hf
  obtain ⟨hi,I,hI,he⟩ := x.equation f hf
  exact ⟨I,hI,he.mono fun _ hw => ⟨hi,hw⟩⟩

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem at_stop (G : Filtration ℝ≥0 m) (r : ℝ≥0) :
    IsStoppingTime G (fun _ => (r : WithTop ℝ≥0)) :=
  isStoppingTime_const G r

private theorem white_shift_field {W : WhiteNoise P F}
    {τ : Ω → ℝ≥0} {f : ℝ → ℝ} {H K : ℝ≥0 → Ω → ℝ → ℝ}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hp : PredictableField F H) (hl : LocallySquareIntegrable P H)
    (h : Dynamics P ξ X f (fun t ω => Real.sqrt 2 * localIntegral W hp hl t ω))
    (he : K = Shift.shiftH τ H) (hk : PredictableField (Shift.filtration hτ) K) :
    ∃ hl' : LocallySquareIntegrable P K,
      Dynamics P (Shift.state τ X) (Shift.path τ X) f
        (fun t ω => Real.sqrt 2 * localIntegral (Shift.randomWhite W hτ) hk hl' t ω) := by
  subst K
  exact ⟨Shift.local_shift τ hl,Shift.white_dyn hτ hp hl h⟩

theorem white_evolution {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u) (r : ℝ≥0) :
    WhiteRandom (Shift.randomWhite W (τ:=fun _ => r) (at_stop F r)) b γ (X r)
      (fun t => X (r+t)) (fun t => u (r+t)) := by
  have h := white_random (b:=b) x
  have hs := at_stop F r
  have hp := h.data.restart (τ:=fun _ => r) hs
  refine ⟨h.range,hp,?_⟩
  intro f hf
  have hpred : PredictableField F (integrand 1 (amplitude b.scheme γ u) (fun p => f p.2)) :=
    predictable_integrand (amplitude_pred b.scheme γ h.data.predictable)
      1 (hf.1.continuous.measurable.comp measurable_snd)
  have hpred' : PredictableField (Shift.filtration hs)
      (integrand 1 (amplitude b.scheme γ (fun t => u (r+t))) (fun p => f p.2)) :=
    predictable_integrand (amplitude_pred b.scheme γ hp.predictable)
      1 (hf.1.continuous.measurable.comp measurable_snd)
  obtain ⟨hl,he⟩ := h.equation f hf
  exact white_shift_field (W:=W) (f:=f)
    (K:=integrand 1 (amplitude b.scheme γ (fun t => u (r+t))) (fun p => f p.2))
    hs hpred hl he rfl hpred'

theorem marked_evolution {D : MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u) (r : ℝ≥0) :
    MarkedRandom (Shift.randomPRM D (τ:=fun _ => r) (at_stop F r)) b γ (X r)
      (fun t => X (r+t)) (fun t => u (r+t)) := by
  have h := marked_random (b:=b) x
  have hs := at_stop F r
  refine ⟨h.range,h.data.restart (τ:=fun _ => r) hs,?_⟩
  intro f hf
  obtain ⟨I,hi,he⟩ := h.equation f hf
  exact ⟨_,Shift.jump_shift (τ:=fun _ => r) hs hi,
    he.restart (fun _ => r) (.of_forall fun _ _ => rfl)⟩

theorem white_deterministic {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhiteRandom W b γ ξ X u) (he : ∀ᵐ w ∂P, ξ w = μ) :
    WhitePath W b.scheme γ μ X u := by
  have p := x.data
  refine ⟨x.range,⟨p.adapted,((p.initial.and he).mono fun _ h => h.1.trans h.2),p.cadlag,p.gaussian,p.predictable,p.leftDensity⟩,?_⟩
  intro f hf
  obtain ⟨hl,h⟩ := x.equation f hf
  obtain ⟨w,hw,hμ⟩ := (h.and he).exists
  refine ⟨hμ ▸ hw.1,hl,?_⟩
  filter_upwards [h,he] with z hz hzμ
  rw [hzμ] at hz
  exact hz.2

theorem marked_deterministic {D : MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedRandom D b γ ξ X u) (he : ∀ᵐ w ∂P, ξ w = μ) :
    MarkedPath D b.scheme γ μ X u := by
  have p := x.data
  refine ⟨x.range,⟨p.adapted,((p.initial.and he).mono fun _ h => h.1.trans h.2),p.cadlag,p.gaussian,p.predictable,p.leftDensity⟩,?_⟩
  intro f hf
  obtain ⟨I,hi,h⟩ := x.equation f hf
  obtain ⟨w,hw,hμ⟩ := (h.and he).exists
  refine ⟨hμ ▸ hw.1,I,hi,?_⟩
  filter_upwards [h,he] with z hz hzμ
  rw [hzμ] at hz
  exact hz.2

end Unified.Local16.Strong
