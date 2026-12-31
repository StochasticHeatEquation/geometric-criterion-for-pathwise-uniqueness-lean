import Unified.DotTakeover.Group13AbsorbingNoise
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Unit strip from a random initial measure. A given density need
only represent the measure almost everywhere, path by path. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open Unified Unified.Stable Unified.Tail Unified.Theory12.HAP Group13.Absorbing
open scoped NNReal ENNReal Unified.Conv
noncomputable section
namespace Unified.Local17

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {G : Ω → ℝ → ℝ} {ξ : Ω → Measure ℝ}
    {u : Paths.Field Ω} {α γ x : ℝ} {K : ℝ≥0∞}

def initialMass (ξ : Ω → Measure ℝ) (x : ℝ) (w : Ω) : ℝ :=
  (∫⁻ z, startKernel x z ∂ξ w).toReal

theorem initialMass_meas (x : ℝ) (hξ : Measurable[F 0] ξ) :
    Measurable[F 0] (initialMass ξ x) := by
  have hk : Measurable (startKernel x) :=
    ((continuous_heatKernel zero_lt_one).measurable.comp
      (measurable_const.sub measurable_id)).ennreal_ofReal
  exact ((Measure.measurable_lintegral hk).comp hξ).ennreal_toReal

theorem initialMass_eq (x : ℝ)
    (hi : ∀ᵐ w ∂P, Integrable (G w) ∧ 0 ≤ᵐ[volume] G w)
    (he : ∀ᵐ w ∂P, ξ w = volume.withDensity (fun y => ENNReal.ofReal (G w y))) :
    initialMass ξ x =ᵐ[P] fun w => heat 1 (G w) x := by
  have hk : Measurable (startKernel x) :=
    ((continuous_heatKernel zero_lt_one).measurable.comp
      (measurable_const.sub measurable_id)).ennreal_ofReal
  filter_upwards [hi,he] with w hw hz
  have hg : AEMeasurable (fun y => ENNReal.ofReal (G w y)) volume :=
    hw.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hl : (∫⁻ z, startKernel x z ∂ξ w) = ENNReal.ofReal (heat 1 (G w) x) := by
    rw [hz,lintegral_withDensity_eq_lintegral_mul₀ hg hk.aemeasurable,
      heat_lint hw.1 hw.2 zero_lt_one]
    apply lintegral_congr
    intro y
    change ENNReal.ofReal (G w y) * startKernel x y =
      startKernel x y * ENNReal.ofReal (G w y)
    exact mul_comm _ _
  rw [initialMass,hl,ENNReal.toReal_ofReal (heat_nonneg_start hw.2 zero_lt_one _)]

theorem initial_clock (hu : Paths.PredictableField F.predictable u)
    (ha : 1 < α) (hg : 0 ≤ γ) (hξ : Measurable[F 0] ξ)
    (hi : ∀ᵐ w ∂P, Integrable (G w) ∧ 0 ≤ᵐ[volume] G w)
    (he : ∀ᵐ w ∂P, ξ w = volume.withDensity (fun y => ENNReal.ofReal (G w y)))
    (hK : K ≠ ∞)
    (hb : P⁻[poleClock α 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
      K * P⁻[fun z => 1 + startPower α γ x G z | F 0] w) :
    (P⁻[poleClock α 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
      K * (1 + startPower α γ x G w)) ∧
    (∀ᵐ w ∂P, clock α 0 1 (pole 1 x γ u) w ≠ ∞) ∧
    (P⁻[fun z => poleClock α 1 1 x γ u z ^ (1/α) | F 0] ≤ᵐ[P] fun w =>
      ((1+K)*2) * ENNReal.ofReal (1 + heat 1 (G w) x ^ γ)) := by
  have ha' := zero_lt_one.trans ha
  let B := fun z => 1 + ENNReal.ofReal (initialMass ξ x z ^ (α*γ))
  have hm : Measurable[F 0] B :=
    measurable_const.add ((initialMass_meas x hξ).pow_const (α*γ)).ennreal_ofReal
  have hB : (fun z => 1 + startPower α γ x G z) =ᵐ[P] B := by
    filter_upwards [initialMass_eq x hi he] with w hw
    simp only [B,hw,startPower]
  have hB' := condLExp_congr_ae (mΩ := F 0) hB
  rw [condLExp_eq_self (F.le 0) P hm] at hB'
  have h : P⁻[poleClock α 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
      K * (1 + startPower α γ x G w) := by
    filter_upwards [hb,hB'.trans hB.symm] with w hw heq
    exact hw.trans_eq (congrArg (fun z => K*z) heq)
  refine ⟨h,?_,?_⟩
  · let A := poleClock α 1 1 x γ u
    have hmA : Measurable A := by
      dsimp only [A]
      rw [← clock_pole hu ha'.le hg]
      exact (pole_pred hu 1 x γ).clock α 0 1
    rw [clock_pole hu ha'.le hg]
    have hf : ∀ᵐ w ∂P, P⁻[A | F 0] w ≠ ∞ := by
      filter_upwards [h] with w hw
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hK
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.ofReal_ne_top⟩)) hw
    apply finite_from_levels hmA (measurable_condLExp' (F 0) P A) hf
    intro n
    exact setLIntegral_condLExp (F.le 0) P A
      (measurableSet_le (measurable_condLExp (F 0) P A) measurable_const)
  · have h₁ := conditional_envelopes F P (poleClock α 1 1 x γ u) (one_div_pos.mpr ha').le
      ((div_le_one ha').mpr ha.le)
    filter_upwards [hi,h,h₁] with w hw hv hh
    exact root_choose ha (heat_nonneg_start hw.2 zero_lt_one x) hv hh

variable [F.IsComplete P] [F.IsRightContinuous]

/-- Both actual convolution branches. The only pathwise comparison
required is the given one-sided strip inequality. -/
theorem d_absorbing_unit_clock {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ ℝ)
    (x : ℝ) (γ : ℝ) (hg' : γ < 1) (hu : Paths.PredictableField F.predictable u)
    (hξ : Measurable[F 0] ξ)
    (hi : ∀ᵐ w ∂P, Integrable (G w) ∧ 0 ≤ᵐ[volume] G w)
    (he : ∀ᵐ w ∂P, ξ w = volume.withDensity (fun y => ENNReal.ofReal (G w y)))
    (M : ℝ≥0 → Ω → Conv.Space)
    (hm : ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime 1,
      (u p.1.toNNReal w p.2 : ℝ) ≤ heat p.1 (G w) p.2 + (M 1 w) p) :
    (∀ (Z : WhiteNoise P F), 1/2 ≤ γ →
      (∀ᵐ w ∂P, (∫⁻ p, Clock.power u (2*γ) w p ∂Clock.spaceTime 1) ≠ ∞) →
      ∀ hM : ∀ᵐ w ∂P, clock 2 0 1 (Conv.integrand 1 γ u) w ≠ ∞,
      Walsh Z Conv.basis (Conv.integrand_pred hu 1 γ) hM M →
      let C := unitConst 2 γ (gaussianConstant (2*γ))
      C ≠ ∞ ∧ whiteCost γ ≠ ∞ ∧
      (P⁻[poleClock 2 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
        C * (1 + startPower 2 γ x G w)) ∧
      ∃ (hf : ∀ᵐ w ∂P, clock 2 0 1 (pole 1 x γ u) w ≠ ∞) (L : ℝ≥0 → Ω → ℝ),
        Walsh Z b (pole_pred hu 1 x γ) hf L ∧
        (P⁻[fun w => ‖L 1 w‖ₑ | F 0] ≤ᵐ[P] fun w =>
          whiteCost γ * ENNReal.ofReal (1 + heat 1 (G w) x ^ γ))) ∧
    (∀ (a : Index) (D : MarkedPRM a P F) (S : Set Point), MeasurableSet S →
      1/a.val ≤ γ →
      (∀ᵐ w ∂P, (∫⁻ p, Clock.power u (a.val*γ) w p ∂Clock.spaceTime 1) ≠ ∞) →
      Jump Conv.basis D (Conv.integrand 1 γ u) 0 1 S M →
      let C := unitConst a.val γ (poissonConstant a (a.val*γ))
      C ≠ ∞ ∧ jumpCost a γ ≠ ∞ ∧
      (P⁻[poleClock a.val 1 1 x γ u | F 0] ≤ᵐ[P] fun w =>
        C * (1 + startPower a.val γ x G w)) ∧
      (∀ᵐ w ∂P, clock a.val 0 1 (pole 1 x γ u) w ≠ ∞) ∧
      ∃ L, Jump b D (pole 1 x γ u) 0 1 S L ∧
        (P⁻[fun w => ‖L 1 w‖ₑ | F 0] ≤ᵐ[P] fun w =>
          jumpCost a γ * ENNReal.ofReal (1 + heat 1 (G w) x ^ γ))) := by
  constructor
  · intro Z hl hf hM j C
    have ha : (1:ℝ) < 2 := by norm_num
    obtain ⟨hg,hj⟩ := exp_range ha hl
    have hc : C ≠ ∞ := unitConst_fin ha le_rfl hj hg hg' ENNReal.ofReal_ne_top
    have h := unit_clock_white_raw hu hj hg hg' hi hf j hm x
    obtain ⟨he',hp,hp'⟩ := initial_clock hu ha hg hξ hi he hc h
    obtain ⟨L,jl,hv⟩ := gaussianPole b Z hu hg hp
    refine ⟨hc,whiteCost_fin hl hg',he',hp,L,jl,?_⟩
    unfold terminalEstimate at hv
    filter_upwards [hv,hp'] with w hw hz
    exact (hw.trans (mul_le_mul_right hz _)).trans_eq (mul_assoc _ _ _).symm
  · intro a D S hS hl hf j C
    obtain ⟨hg,hj⟩ := exp_range a.property.1 hl
    have hc : C ≠ ∞ := unitConst_fin a.property.1 a.property.2.le hj hg hg' ENNReal.ofReal_ne_top
    have h := unit_clock_jump_raw hu hj hg hg' hi hf hS j hm x
    obtain ⟨he',hp,hp'⟩ := initial_clock hu a.property.1 hg hξ hi he hc h
    obtain ⟨L,jl,hv⟩ := jumpPole b D hS hu hg hp
    refine ⟨hc,jumpCost_fin hl hg',he',hp,L,jl,?_⟩
    unfold terminalEstimate at hv
    filter_upwards [hv,hp'] with w hw hz
    exact (hw.trans (mul_le_mul_right hz _)).trans_eq (mul_assoc _ _ _).symm

end Unified.Local17

#check Unified.Local17.d_absorbing_unit_clock
#print axioms Unified.Local17.initialMass_eq
#print axioms Unified.Local17.initial_clock
#print axioms Unified.Local17.d_absorbing_unit_clock
