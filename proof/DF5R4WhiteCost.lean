import DF5R3WhiteWindow
import Unified.Local20.WindowUnstop
import Unified.ConvMild

/-! Gaussian space-time L² norm, first moment. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window.White
open scoped Unified.Conv
open Couple.Lip
set_option maxHeartbeats 800000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {T : ℝ≥0} {g : Mild.Test} {I : ℝ≥0 → Ω → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {ρ : Ω → WithTop ℝ≥0} {M L : ℝ≥0 → Ω → Conv.Space}

omit [F.IsRightContinuous] in
theorem white_cut_clock (hγ : 1/(2:ℝ) ≤ γ) (hγ' : γ < 1)
    (hu : Paths.PredictableField F.predictable u) (hr : IsStoppingTime F ρ)
    (T : ℝ≥0) {C : ℝ} (hC : ∀ s y, ‖Conv.atom T s y‖ ≤ C) (ω : Ω)
    (hf : budget ρ u T ω ≠ ∞) :
    Tail.clock (2:ℝ) 0 T (keep T γ ρ u) ω ^ (1/(2:ℝ)) ≤
      (‖C‖ₑ ^ (2:ℝ) * 2) ^ (1/(2:ℝ)) * budget ρ u T ω ^ γ := by
  let R := budget ρ u T ω
  let f := slice (stopField ρ (realField u)) ω
  have ha := (by norm_num : (0:ℝ) < 2)
  have hg := (one_div_pos.mpr ha).trans_le hγ
  have hj := (div_le_iff₀' ha).mp hγ
  have hj' := mul_lt_of_lt_one_right ha hγ'
  have hm : Measurable f := slice_meas (show Tail.Pred F (stopField ρ (realField u))
    from (val_pred hu).stopField hr) ω
  have hR : R ≠ 0 := by unfold R budget; positivity
  have h1 : (∫⁻ p, ‖f p‖ₑ ∂Clock.spaceTime T) ≤ R := by
    refine le_trans ?_ (show massInt u T ω ≤ R from le_add_self.trans le_self_add)
    refine lintegral_mono fun p => ?_
    simp only [f,slice,stopField,realField,val]
    split <;> simp
  have h2 : eLpNorm' f 2 (Clock.spaceTime T) ≤ R := by
    have hb : eLpNorm f 2 (Clock.spaceTime T) ≤ R := le_add_self
    rwa [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hm.aestronglyMeasurable,
      ENNReal.toReal_ofNat] at hb
  have hi := power_bound hj hj' hR hf hm (Clock.spaceTime T) h1 h2
  have hx : Tail.clock (2:ℝ) 0 T (keep T γ ρ u) ω ≤
      ‖C‖ₑ ^ (2:ℝ) * (2 * R ^ ((2:ℝ)*γ)) := by
    refine le_trans ?_ (mul_le_mul_right hi _)
    rw [Tail.prod_clock (keep_pred hr hu T γ),NNReal.coe_zero,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg ha.le eNorm_ne_top).ne]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := (T:ℝ))))] with p hp
    simp only [keep,f,slice,realField,stopField,Real.toNNReal_pos.mpr hp.1,true_and]
    split
    · simp only [Conv.integrand,← ofReal_norm,norm_smul,Real.norm_of_nonneg
        (Real.rpow_nonneg (NNReal.coe_nonneg _) _),Real.norm_of_nonneg (NNReal.coe_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
        ENNReal.mul_rpow_of_nonneg _ _ ha.le,
        ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hg.le,← ENNReal.rpow_mul]
      rw [mul_comm γ (2:ℝ),mul_comm]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        ((hC _ _).trans (le_abs_self C))) ha.le) _
    · simp [ENNReal.zero_rpow_of_pos ha]
  refine (ENNReal.rpow_le_rpow hx (by positivity)).trans_eq ?_
  rw [← mul_assoc,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,
    show (2:ℝ)*γ*(1/(2:ℝ)) = γ by field_simp]

theorem white_mass_bound {ξ : Ω → FiniteMeasure ℝ} (px : Shift.WhiteEvolution W γ ξ X u)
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


theorem white_mass_fin (px : Gaussian.Solution W γ μ X u) (T : ℝ≥0) :
    (∫⁻ ω, massInt u T ω ∂P) < ∞ := by
  refine white_mass_bound (μ:=μ) (Shift.white_of_solution px) (fun t => ?_) T
  rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with h|h
  · subst t
    refine (lintegral_congr_ae (f:=fun ω => ENNReal.ofReal ((X 0 ω : Measure ℝ).real univ))
      (g:=fun _ => ENNReal.ofReal ((μ : Measure ℝ).real univ)) ?_).trans_le ?_
    · filter_upwards [px.paths.initial] with ω hw
      rw [hw]
    · rw [lintegral_const,measure_univ,mul_one]
  have ht := (CriticalGeometry.gaussianMassVariation px.weakSolution).1 (t:ℝ) (NNReal.coe_pos.mpr h)
  rw [Real.toNNReal_coe] at ht
  have hn : 0 ≤ᵐ[P] (fun ω => (X t ω : Measure ℝ).real univ) :=
    ae_of_all _ fun _ => measureReal_nonneg
  exact (ofReal_integral_eq_lintegral_ofReal ht.1 hn).symm.trans_le (ENNReal.ofReal_le_ofReal ht.2)

end Unified.Local20.Window.White

#check @Unified.Local20.Window.White.white_cut_clock
#print axioms Unified.Local20.Window.White.white_cut_clock
#check @Unified.Local20.Window.White.white_mass_bound
#print axioms Unified.Local20.Window.White.white_mass_bound
#check @Unified.Local20.Window.White.white_mass_fin
#print axioms Unified.Local20.Window.White.white_mass_fin
