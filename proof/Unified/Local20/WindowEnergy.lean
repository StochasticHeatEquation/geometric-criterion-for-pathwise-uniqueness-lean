import Unified.Local20.WindowBefore

/-! The stopped norm of u is bounded by the norm of the initial heat
plus the stochastic convolution stopped at the same time. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open scoped Unified.Conv
open Couple.Lip
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {T : ℝ≥0} {g : Mild.Test} {I : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {ρ : Ω → WithTop ℝ≥0} {M L : ℝ≥0 → Ω → Conv.Space}

def realField (u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) : ℝ := u t ω y

def sectionNorm (ρ : Ω → WithTop ℝ≥0) (u : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) :=
  eLpNorm (slice (stopField ρ (realField u)) ω) 2 (Clock.spaceTime T)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem cut_meas (hr : IsStoppingTime F ρ) (hu : Paths.PredictableField F.predictable u)
    (T : ℝ≥0) : Measurable (sectionNorm ρ u T) := by
  have hp : PredictableField F (stopField ρ (realField u)) := (val_pred hu).stopField hr
  change Measurable (fun ω => sectionNorm ρ u T ω)
  simp only [sectionNorm,norm_energy hp]
  exact ((hp.measurable_pathEnergy T).mono (F.le _) le_rfl).pow_const _

theorem cut_output (px : Shift.JumpEvolution D γ ξ X u) (hr : IsStoppingTime F ρ)
    (j : Tail.Jump Conv.basis D (Conv.integrand T γ u) 0 T univ M)
    (hu : ∀ᵐ ω ∂P, Conv.Represents T (ξ ω) u M ω)
    (k : Tail.Jump Conv.basis D (keep T γ ρ u) 0 T univ L) :
    ∀ᵐ ω ∂P, sectionNorm ρ u T ω ≤ ‖Conv.init T (ξ ω)‖ₑ + Tail.maximum 0 T L ω := by
  have hs : Clock.spaceTime T ≤ volume := by rw [Conv.spaceTime_eq]; exact Measure.restrict_le_self
  have hp : Tail.Pred F (stopField ρ (realField u)) := (val_pred px.paths.predictable).stopField hr
  filter_upwards [keep_before px hr j k,hu,k.zero] with ω hw ht hz
  calc
    sectionNorm ρ u T ω ≤ eLpNorm (Conv.init T (ξ ω) + L T ω : Conv.Space) 2 (Clock.spaceTime T) := by
      apply eLpNorm_mono_ae (slice_meas hp ω).aestronglyMeasurable
      have hm : ∀ᵐ p ∂Clock.spaceTime T, p ∈ Prod.fst ⁻¹' Ioc (0:ℝ) T := by
        rw [Conv.spaceTime_eq]
        exact ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)
      filter_upwards [hm,hw,ae_mono hs ht.2.1,
        ae_mono hs (Lp.coeFn_add (Conv.init T (ξ ω)) (M T ω)),
        ae_mono hs (Lp.coeFn_add (Conv.init T (ξ ω)) (L T ω))] with p hz' he h1 h2 h3
      simp only [slice,stopField]
      split
      · next h =>
        rw [Conv.field,indicator_of_mem hz',h2,Pi.add_apply,he h.2] at h1
        rw [h3,Pi.add_apply,realField,h1]
      · rw [norm_zero]; exact norm_nonneg _
    _ ≤ ‖Conv.init T (ξ ω) + L T ω‖ₑ := by rw [Lp.eNorm_def]; exact eLpNorm_mono_measure _ hs
    _ ≤ ‖Conv.init T (ξ ω)‖ₑ + ‖L T ω‖ₑ := eNorm_add_le _ _
    _ ≤ _ := by
      gcongr
      refine le_iSup₂_of_le (T:ℝ) (show (T:ℝ) ∈ Icc ((0:ℝ≥0):ℝ) T from
        ⟨T.val_nonneg,le_rfl⟩) ?_
      rw [Real.toNNReal_coe,hz 0 le_rfl,sub_zero]

end Unified.Local20.Window
#print axioms Unified.Local20.Window.cut_output
