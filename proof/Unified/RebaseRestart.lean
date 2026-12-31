import Unified.RebaseStart
import Unified.RebaseKernel

/-! The joint driver law under actual restriction to a past event, and
the weak equations on the unchanged usual filtration under an equivalent
probability tilt by this same event. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {γ : ℝ} {b : Index} {W : WhiteNoise P F} {N : MarkedPRM b P F}
    {ξ η : Ω → FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {B : Set Ω} {S : Type*} [MeasurableSpace S] {Z : Ω → S}

theorem cond_joint {Ω : Type*} {g : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Set Ω} {Z : Ω → S}
    {E : Type*} [MeasurableSpace E]
    {V : Ω → E} (hg : g ≤ m) (hB : MeasurableSet[g] B)
    (hz : Measurable[g] Z) (hm : Measurable[m] V)
    (hi : Indep g (MeasurableSpace.comap V inferInstance) P) :
    (ProbabilityTheory.cond P B).map (fun ω => (Z ω,V ω)) =
      ((ProbabilityTheory.cond P B).map Z).prod (P.map V) := by
  have hz' := hz.mono hg le_rfl
  rw [ProbabilityTheory.cond,Measure.map_smul,Measure.map_smul,Measure.prod_smul_left]
  congr 1
  apply Measure.ext_prod
  intro A C ha hc
  rw [Measure.map_apply (hz'.prodMk hm) (ha.prod hc),Measure.prod_prod,Measure.map_apply hz' ha,
    Measure.map_apply hm hc,Measure.restrict_apply (hz' ha),Measure.restrict_apply
      ((hz'.prodMk hm) (ha.prod hc))]
  change P ((Z ⁻¹' A ∩ V ⁻¹' C) ∩ B) = _
  rw [inter_right_comm]
  exact (Indep_iff _ _ _).mp hi _ _ ((hz ha).inter hB) ⟨C,hc,rfl⟩
  · exact hz'.aemeasurable
  · exact (hz'.prodMk hm).aemeasurable

theorem white_cond_joint (W : WhiteNoise P F) (hB : MeasurableSet[hτ.measurableSpace] B)
    (hz : Measurable[hτ.measurableSpace] Z) :
    P[|B].map (fun ω => (Z ω,samples (randomWhite W hτ).value id ω)) =
      (P[|B].map Z).prod (P.map (samples W.value id)) := by
  have hw : Measurable (samples (randomWhite W hτ).value id) :=
    measurable_pi_iff.mpr fun _ => (randomWhite W hτ).measurable _
  rw [cond_joint hτ.measurableSpace_le hB hz hw (random_white_initial W hτ),
    white_joint (randomWhite W hτ) W id]

theorem jump_cond_joint (N : MarkedPRM b P F) (hB : MeasurableSet[hτ.measurableSpace] B)
    (hz : Measurable[hτ.measurableSpace] Z) :
    P[|B].map (fun ω => (Z ω,(randomPRM N hτ).N ω)) =
      (P[|B].map Z).prod (P.map N.N) := by
  have hm : Measurable (randomPRM N hτ).N :=
    Measure.measurable_of_measurable_coe _ (randomPRM N hτ).eval
  rw [cond_joint hτ.measurableSpace_le hB hz hm (prm_independent hτ N),
    prm_law (randomPRM N hτ) N]

omit [F.IsRightContinuous] in
theorem past_zero (hB : MeasurableSet[hτ.measurableSpace] B) :
    MeasurableSet[filtration hτ 0] B := by rwa [zero]

theorem WhiteStart.rebase_restart (h : WhiteStart W γ ξ X u)
    (hB : MeasurableSet[hτ.measurableSpace] B) :
    WhiteStart (rebaseWhite (randomWhite W hτ) (past_zero hτ hB))
      γ (state τ X) (path τ X) (density τ u) :=
  (h.restart hτ).rebase (past_zero hτ hB)

theorem JumpStart.rebase_restart (h : JumpStart N γ ξ X u)
    (hB : MeasurableSet[hτ.measurableSpace] B) :
    JumpStart (rebasePRM (randomPRM N hτ) (past_zero hτ hB))
      γ (state τ X) (path τ X) (density τ u) :=
  (h.restart hτ).rebase (past_zero hτ hB)
theorem coupled_white_event (hx : WhiteStart W γ ξ X u) (hy : WhiteStart W γ η Y v)
    (hB : MeasurableSet[hτ.measurableSpace] B) :
    let V := rebaseWhite (randomWhite W hτ) (past_zero hτ hB)
    WhiteStart V γ (state τ X) (path τ X) (density τ u) ∧
    WhiteStart V γ (state τ Y) (path τ Y) (density τ v) ∧
    P[|B].map (fun ω => ((state τ X ω,state τ Y ω),samples V.value id ω)) =
      (P[|B].map (fun ω => (state τ X ω,state τ Y ω))).prod (P.map (samples W.value id)) :=
  ⟨hx.rebase_restart hτ hB,hy.rebase_restart hτ hB,
    white_cond_joint hτ W hB ((read_stopping hτ hx.1.paths.adapted hx.1.paths.cadlag).prodMk
      (read_stopping hτ hy.1.paths.adapted hy.1.paths.cadlag))⟩

theorem coupled_jump_event (hx : JumpStart N γ ξ X u) (hy : JumpStart N γ η Y v)
    (hB : MeasurableSet[hτ.measurableSpace] B) :
    let V := rebasePRM (randomPRM N hτ) (past_zero hτ hB)
    JumpStart V γ (state τ X) (path τ X) (density τ u) ∧
    JumpStart V γ (state τ Y) (path τ Y) (density τ v) ∧
    P[|B].map (fun ω => ((state τ X ω,state τ Y ω),V.N ω)) =
      (P[|B].map (fun ω => (state τ X ω,state τ Y ω))).prod (P.map N.N) :=
  ⟨hx.rebase_restart hτ hB,hy.rebase_restart hτ hB,
    jump_cond_joint hτ N hB ((read_stopping hτ hx.1.paths.adapted hx.1.paths.cadlag).prodMk
      (read_stopping hτ hy.1.paths.adapted hy.1.paths.cadlag))⟩

end Unified.Shift
