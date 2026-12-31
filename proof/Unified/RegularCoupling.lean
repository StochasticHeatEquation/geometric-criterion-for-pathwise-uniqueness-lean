import Unified.RegularRestart

/-! Canonical adapted density readings and full coupled restarts on the original space.
The regularity quantifier is for each fixed positive delay. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {τ : Ω → ℝ≥0} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {ξ η : Ω → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} {γ α : ℝ} {a : Index}
    {W : WhiteNoise P F} {D : MarkedPRM a P F}
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem Fixed.reading (hf : Fixed X P) (ha : Adapted F X) {t : ℝ≥0} (ht : 0 < t) :
    Measurable[F t] (fun ω => recoveredProfile (X t ω)) ∧
    ∀ᵐ ω ∂P, (X t ω : Measure ℝ) = Paths.densityMeasure (recoveredProfile (X t ω)) := by
  obtain ⟨f,_,h⟩ := hf t ht
  exact ⟨measurable_recover.comp (ha t), h.mono fun ω hw => recover_spec ⟨f ω,hw⟩⟩

theorem white_delay (h : Gaussian.Solution W γ μ X u) {t : ℝ≥0} (ht : 0 < t) :
    Measurable[(stopping hτ t).measurableSpace] (fun ω => recoveredProfile (X (τ ω+t) ω)) ∧
    ∀ᵐ ω ∂P, (X (τ ω+t) ω : Measure ℝ) =
      Paths.densityMeasure (recoveredProfile (X (τ ω+t) ω)) := by
  have hr := (restart_white_full hτ h).1
  exact hr.2.reading hr.1.paths.adapted ht

theorem jump_delay (h : Stable.LocalSolution D γ μ X u) {t : ℝ≥0} (ht : 0 < t) :
    Measurable[(stopping hτ t).measurableSpace] (fun ω => recoveredProfile (X (τ ω+t) ω)) ∧
    ∀ᵐ ω ∂P, (X (τ ω+t) ω : Measure ℝ) =
      Paths.densityMeasure (recoveredProfile (X (τ ω+t) ω)) := by
  have hr := (restart_jump_full hτ h).1
  exact hr.2.reading hr.1.paths.adapted ht

theorem coupled_white_full (hx : WhiteStart W γ ξ X u) (hy : WhiteStart W γ η Y v) :
    WhiteStart (randomWhite W hτ) γ (state τ X) (path τ X) (density τ u) ∧
    WhiteStart (randomWhite W hτ) γ (state τ Y) (path τ Y) (density τ v) ∧
    P.map (fun ω => ((state τ X ω,state τ Y ω),samples (randomWhite W hτ).value id ω)) =
      (P.map (fun ω => (state τ X ω,state τ Y ω))).prod (P.map (samples W.value id)) :=
  ⟨hx.restart hτ,hy.restart hτ,(coupled_white hτ hx.1 hy.1).2.2⟩

theorem coupled_jump_full (hx : JumpStart D γ ξ X u) (hy : JumpStart D γ η Y v) :
    JumpStart (randomPRM D hτ) γ (state τ X) (path τ X) (density τ u) ∧
    JumpStart (randomPRM D hτ) γ (state τ Y) (path τ Y) (density τ v) ∧
    P.map (fun ω => ((state τ X ω,state τ Y ω),(randomPRM D hτ).N ω)) =
      (P.map (fun ω => (state τ X ω,state τ Y ω))).prod (P.map D.N) :=
  ⟨hx.restart hτ,hy.restart hτ,prm_joint_past hτ D
    ((read_stopping hτ hx.1.paths.adapted hx.1.paths.cadlag).prodMk
      (read_stopping hτ hy.1.paths.adapted hy.1.paths.cadlag))⟩

section Finite
variable {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime F σ) (hf : ∀ᵐ ω ∂P, σ ω ≠ ⊤)

theorem white_delay_ae (h : Gaussian.Solution W γ μ X u) {t : ℝ≥0} (ht : 0 < t) :
    Measurable[(finiteVersion_add_stop hσ hf t).measurableSpace]
      (fun ω => recoveredProfile (X (finiteVersion σ ω+t) ω)) ∧
    ∀ᵐ ω ∂P, (X (finiteVersion σ ω+t) ω : Measure ℝ) =
      Paths.densityMeasure (recoveredProfile (X (finiteVersion σ ω+t) ω)) := by
  rw [finiteVersion_add_space hσ hf]
  exact white_delay (finiteVersion_stop hσ hf) h ht

theorem jump_delay_ae (h : Stable.LocalSolution D γ μ X u) {t : ℝ≥0} (ht : 0 < t) :
    Measurable[(finiteVersion_add_stop hσ hf t).measurableSpace]
      (fun ω => recoveredProfile (X (finiteVersion σ ω+t) ω)) ∧
    ∀ᵐ ω ∂P, (X (finiteVersion σ ω+t) ω : Measure ℝ) =
      Paths.densityMeasure (recoveredProfile (X (finiteVersion σ ω+t) ω)) := by
  rw [finiteVersion_add_space hσ hf]
  exact jump_delay (finiteVersion_stop hσ hf) h ht

end Finite
end Unified.Shift
