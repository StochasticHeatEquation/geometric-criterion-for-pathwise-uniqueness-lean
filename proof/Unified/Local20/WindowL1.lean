import Unified.Local20.WindowMass
import Unified.LipOutput
import Unified.RenewDensity

/-! The mean spacetime mass follows from the current-density identity
and the deterministic-time specialization of the stopped mass bound. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open Couple.Lip
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {T : ℝ≥0} {g : Mild.Test} {I : ℝ≥0 → Ω → ℝ}

def massInt (u : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) :=
  ∫⁻ p, ‖val u ω p‖ₑ ∂Clock.spaceTime T

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem val_pred (p : Paths.PredictableField F.predictable u) :
    PredictableField F (fun t ω y => (u t ω y : ℝ)) :=
  NNReal.continuous_coe.measurable.comp p

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem massInt_meas (p : Paths.PredictableField F.predictable u) (T : ℝ≥0) :
    Measurable (massInt u T) := by
  let : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  have h : Tail.Pred F (fun t ω y => (u t ω y : ℝ)) := val_pred p
  exact h.meas.eNorm.lintegral_prod_right' (ν := Clock.spaceTime T)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem massInt_fin {ξ : Ω → FiniteMeasure ℝ} (px : Shift.JumpEvolution D γ ξ X u)
    (hmass : ∀ t, (∫⁻ ω, ENNReal.ofReal ((X t ω : Measure ℝ).real univ) ∂P) ≤
      ENNReal.ofReal ((μ : Measure ℝ).real univ)) (T : ℝ≥0) :
    (∫⁻ ω, massInt u T ω ∂P) < ∞ := by
  have p : Tail.Pred F (fun t ω y => (u t ω y : ℝ)) := val_pred px.paths.predictable
  obtain ⟨Y,hY,heY⟩ := Shift.path_version (fun t => (px.paths.adapted t).mono (F.le _) le_rfl)
    px.paths.cadlag
  let b := fun ω (s : ℝ) => ENNReal.ofReal ((Y s.toNNReal ω : Measure ℝ).real univ)
  have hm : Measurable (Function.uncurry b) :=
    (((Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_subtypeVal.comp (hY.comp ((measurable_real_toNNReal.comp
        measurable_snd).prodMk measurable_fst)))).ennreal_toReal).ennreal_ofReal
  have he : massInt u T =ᵐ[P] fun ω => ∫⁻ s in Ioc (0:ℝ) T, b ω s := by
    filter_upwards [px.paths.current_density T,heY] with ω hw hy
    change (∫⁻ p, ‖val u ω p‖ₑ ∂Clock.spaceTime T) = _
    rw [Clock.spaceTime,lintegral_prod _ (show Measurable (val u ω) from
      slice_meas p ω).eNorm.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hw] with s hs
    unfold b
    rw [← hy,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),hs,
      Paths.densityMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    simp only [val,Real.eNorm_of_nonneg (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal]
  rw [lintegral_congr_ae he,lintegral_lintegral_swap hm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ =>
    ENNReal.ofReal ((μ : Measure ℝ).real univ)) ?_) ?_
  · intro s
    refine le_trans (lintegral_mono_ae ?_) (hmass s.toNNReal)
    filter_upwards [heY] with ω hw
    simp only [b,hw,le_refl]
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (by finiteness) (by simp)

theorem massInt_restart (px : Stable.LocalSolution D γ μ X u) (hτ : Stopped F τ) (T : ℝ≥0) :
    (∫⁻ ω, massInt (Shift.density τ u) T ω ∂P) < ∞ := by
  refine massInt_fin (μ := μ) ((Shift.jump_of_solution px).restart hτ) (fun t => ?_) T
  obtain ⟨hi,hb⟩ := mass_stop px (τ := fun ω => τ ω+t) (Shift.stopping hτ t)
  have hn : 0 ≤ᵐ[P] (fun ω => (X (τ ω+t) ω : Measure ℝ).real univ) :=
    ae_of_all _ fun _ => measureReal_nonneg
  exact (ofReal_integral_eq_lintegral_ofReal hi hn).symm.trans_le (ENNReal.ofReal_le_ofReal hb)

end Unified.Local20.Window
#print axioms Unified.Local20.Window.massInt_fin
