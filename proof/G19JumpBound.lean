import G19Full
import Unified.LipContract

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Physical27 Unified.Theory10 Unified.Couple.Lip Unified.Conv Unified.Stable
open scoped NNReal ENNReal Topology InnerProductSpace Unified.Conv
noncomputable section
namespace SHEUnified.Group19.Killed.Full
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {R S T r t d : ℝ≥0} {K : Flow} {U : Set ℝ}
    {τ : Ω → WithTop ℝ≥0} {L : ℝ} {α : ℝ} {a : Stable.Index}
    {b u v f : Field Ω} {M N Z : ℝ≥0 → Ω → Conv.Space}

def cost (τ : Ω → WithTop ℝ≥0) (f : Field Ω) (S : ℝ≥0) (w : Ω) :=
  eLpNorm (slice (stopField τ f) w) 2 (Clock.spaceTime S)

theorem cost_meas (hτ : IsStoppingTime F τ) (hp : PredictableField F f)
    (S : ℝ≥0) : Measurable (cost τ f S) := by
  change Measurable (fun w => cost τ f S w)
  simp only [cost,norm_energy (hp.stopField hτ)]
  exact (((hp.stopField hτ).measurable_pathEnergy S).mono (F.le _) le_rfl).pow_const _

theorem cost_point [F.IsRightContinuous] (hp : PredictableField F f)
    (n : ℕ) (S : ℝ≥0) (w : Ω) : cost (energyStop f n) f S w ≤ (n:ℝ≥0∞) ^ (1/2:ℝ) := by
  rw [cost,norm_energy (hp.stopField (hp.isStoppingTime_energyStop n))]
  exact ENNReal.rpow_le_rpow (energy_bound _ _ _ _) (by norm_num)

theorem cost_finite [F.IsRightContinuous] [IsProbabilityMeasure P]
    (hp : PredictableField F f) (n : ℕ) (S : ℝ≥0) :
    (∫⁻ w, cost (energyStop f n) f S w ∂P) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (cost_point hp n S))
  rw [lintegral_const,measure_univ,mul_one]
  exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by finiteness)).ne

theorem short_norm_signed (A : Heat) (hb : Multiplier F U b L) (ht : S ≤ r+d) {w : Ω}
    (hz : cost τ f r w = 0) :
    ∀ᵐ p ∂Clock.spaceTime S, ‖slice (Theory10.drive A S b (stopField τ f)) w p‖ ≤
      (L * heatNorm d) * ‖slice (stopField τ f) w p‖ := by
  have hae := (eLpNorm_eq_zero_iff (p:=2) (by norm_num)
    (f:=slice (stopField τ f) w) (μ:=Clock.spaceTime r)).mp hz
  unfold EventuallyEq at hae
  rw [spaceTime_eq,ae_restrict_iff' (measurable_fst measurableSet_Ioc)] at hae
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurable_fst measurableSet_Ioc),ae_restrict_of_ae hae]
    with p hp he
  have hs := Real.toNNReal_pos.mpr hp.1
  by_cases h : p.1.toNNReal ≤ r
  · have e : stopField τ f p.1.toNNReal w p.2 = 0 :=
      he ⟨hp.1,Real.toNNReal_le_iff_le_coe.mp h⟩
    simp [slice,Theory10.drive,e]
  rw [slice,slice,Theory10.drive,if_pos hs,norm_smul,norm_mul,mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact mul_le_mul (hb.bound ..) (A.le p.2 (le_of_not_ge h) ht) (norm_nonneg _) hb.nonneg

/-- Heat atoms at a shorter observation vanish after it. This makes the
clock estimate apply at the original integration horizon. -/
theorem short_atom_zero (A : Heat) (h : S ≤ t) (y : ℝ) : A.atom S t y = 0 := by
  apply Lp.ext
  filter_upwards [A.dom S t y,Conv.atom_ae S t y,Lp.coeFn_zero ℝ 2 (volume : Measure Plane)]
    with p hp he hz
  rw [hz,Pi.zero_apply]
  have h' : ¬ ((t:ℝ) < p.1 ∧ p.1 < (S:ℝ)) :=
    fun e => not_lt_of_ge (NNReal.coe_le_coe.mpr h) (e.1.trans e.2)
  rw [he,if_neg h',norm_zero] at hp
  exact norm_le_zero_iff.mp hp

theorem short_clock (A : Heat) (hb : Multiplier F U b L) (hU : MeasurableSet U)
    (hp : PredictableField F f) (hτ : IsStoppingTime F τ)
    (ha : 0 < α) (ha' : α ≤ 2) (ht : S ≤ r+d)
    {w : Ω} (hz : cost τ f r w = 0) (T : ℝ≥0) :
    Tail.clock α 0 T (Theory10.drive A S b (stopField τ f)) w ^ (1/α) ≤
      factor α U S * (ENNReal.ofReal (L * heatNorm d) * cost τ f S w) := by
  let Z := slice (Theory10.drive A S b (stopField τ f)) w
  let B : Set Plane := Prod.snd ⁻¹' U
  let ν := Clock.spaceTime S
  have pr := Theory10.drive_pred A hb (hp.stopField hτ) S
  have hB : MeasurableSet B := measurable_snd hU
  have hZ : Measurable Z := slice_meas pr w
  have hr : eLpNorm Z (ENNReal.ofReal α) (Clock.spaceTime T) ≤
      eLpNorm Z (ENNReal.ofReal α) (ν.restrict B) := by
    let E : Set Plane := Prod.fst ⁻¹' Ioc (0:ℝ) (S:ℝ)
    have hE : MeasurableSet E := measurable_fst measurableSet_Ioc
    have e : E.indicator (B.indicator Z) = Z := by
      funext p
      by_cases h : p.2 ∈ U
      · have hb' : p ∈ B := h
        by_cases h' : p ∈ E
        · rw [indicator_of_mem h',indicator_of_mem hb']
        rw [indicator_of_notMem h']
        by_cases ht' : 0 < p.1.toNNReal
        · have ht'' : S ≤ p.1.toNNReal := le_of_not_ge fun he =>
            h' ⟨Real.toNNReal_pos.mp ht',Real.toNNReal_le_iff_le_coe.mp he⟩
          simp [Z,slice,Theory10.drive,short_atom_zero A ht'']
        simp [Z,slice,Theory10.drive,ht']
      have hb' : p ∉ B := h
      simp [indicator,hb',Z,slice,Theory10.drive,hb.supp _ w p.2 h]
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet]
    unfold ν
    rw [spaceTime_eq S,← eLpNorm_indicator_eq_eLpNorm_restrict hE.nullMeasurableSet,e]
    exact eLpNorm_mono_measure _ (LinearInputs16.time_le T)
  have hpq : ENNReal.ofReal α ≤ 2 := by simpa using ENNReal.ofReal_le_ofReal ha'
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (μ:=ν.restrict B) (f:=Z) hpq (ENNReal.ofReal_pos.mpr ha)
  rw [Measure.restrict_apply_univ,ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofNat,mul_comm] at hle
  rw [clock_norm ha pr]
  refine hr.trans (hle.trans (mul_le_mul_right ?_ _))
  refine (eLpNorm_mono_measure Z Measure.restrict_le_self).trans ?_
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hZ.aestronglyMeasurable
    (short_norm_signed A hb ht hz) 2

end SHEUnified.Group19.Killed.Full
end
