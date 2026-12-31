import Unified.Local16.Single
import Unified.Local16.PowerSupport
import Unified.Local16.Sublinear

/-! Remove the energy stops after absorbing the sublinear convolution term.
Constants are uniform over stops, for the given bounded support. -/
open MeasureTheory Set Filter Topology SheTheorem Unified.Stable Unified.Couple
  Unified.Couple.Lip Unified.Conv
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Single

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ : ℝ} {T : ℝ≥0} {τ : Ω → WithTop ℝ≥0}

def energyK (a : Index) (γ : ℝ) (A : Set ℝ) (T : ℝ≥0) :=
  stableK a * (ENNReal.ofReal (heatNorm T) * factor (a.val * γ) A T ^ γ)

theorem energyK_ne (a : Index) (hV : volume A ≠ ∞) (hγ : 0 < γ) (hg : γ ≤ 1) (T : ℝ≥0) :
    energyK a γ A T ≠ ∞ := by
  have ha := zero_lt_one.trans a.property.1
  have hf := factor_finite (mul_pos ha hγ)
    ((mul_le_of_le_one_right ha.le hg).trans a.property.2.le) (Or.inr hV) T
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hγ.le hf))

theorem conv_sublinear (a : Index) (ha : MeasurableSet A) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hg : γ ≤ 1) (hu : Paths.PredictableField F.predictable u)
    (hτ : IsStoppingTime F τ) (T : ℝ≥0) (ω : Ω) :
    Tail.clock a.val 0 T (Lip.driver (shifted A ξ γ) T τ u 0) ω ^ (1/a.val) ≤
      (ENNReal.ofReal (heatNorm T) * factor (a.val * γ) A T ^ γ) * error τ u 0 T ω ^ γ := by
  have hb := shifted_coeff ha hξ hγ.le hg
  have hp := driver_pred hτ hb hu (zero_pred F) T
  have hf := (diff_pred hu (zero_pred F)).stopField hτ
  rw [mul_assoc,← ENNReal.mul_rpow_of_nonneg _ _ hγ.le]
  refine power_clock a ha hγ hg hp T ω (slice_supported hb T τ u 0 ω)
    (slice_meas (show Tail.Pred F (stopField τ (diff u 0)) from hf) ω) ?_
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p h
  exact convolution_point ha hξ hγ hg (Real.toNNReal_pos.mpr h.1) T ω p.2

variable [F.IsComplete P] [F.IsRightContinuous]

theorem energy_bound_uniform (ha : MeasurableSet A) (hV : volume A ≠ ∞) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hg : γ < 1) (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (T : ℝ≥0) (n : ℕ) :
    (∫⁻ ω, error (energyStop (diff u 0) n) u 0 T ω ∂P) ≤
      2 * ‖init T μ‖ₑ + allowance (2 * energyK a γ A T) γ := by
  let τ := energyStop (diff u 0) n
  have hα := zero_lt_one.trans a.property.1
  have hb := shifted_coeff ha hξ hγ.le hg.le
  have hp := diff_pred hx.paths.predictable (zero_pred F)
  have hτ : IsStoppingTime F τ := hp.isStoppingTime_energyStop n
  have hfin := clock_finite hα a.property.2.le (Or.inr hV) hb hx.paths.predictable (zero_pred F) T n
  refine absorb (energyK_ne a hV hγ hg.le T) hγ.le hg (error_finite hp n T) ?_
  refine (single_estimate hb hx hτ (ae_of_all _ hfin)).trans ?_
  unfold energyK
  rw [mul_assoc]
  apply add_le_add_right
  apply mul_le_mul_right
  have hf := factor_finite (mul_pos hα hγ)
    ((mul_le_of_le_one_right hα.le hg.le).trans a.property.2.le) (Or.inr hV) T
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hγ.le hf))]
  exact lintegral_mono (conv_sublinear a ha hξ hγ hg.le hx.paths.predictable hτ T)

theorem energy_finite (ha : MeasurableSet A) (hV : volume A ≠ ∞) (hξ : 0 < ξ)
    (hγ : 0 < γ) (hg : γ < 1) (hx : JumpEquation D (shifted A ξ γ) μ X u)
    (T : ℝ≥0) :
    (∫⁻ ω, eLpNorm (slice (diff u 0) ω) 2 (Clock.spaceTime T) ∂P) < ∞ := by
  have hb := shifted_coeff ha hξ hγ.le hg.le
  obtain ⟨M,_,hu⟩ := hx.mild hb.meas hb.nonneg T
  have hp := diff_pred hx.paths.predictable (zero_pred F)
  have hm (n : ℕ) := error_meas (hp.isStoppingTime_energyStop n) hp T
  have hfin : 2 * ‖init T μ‖ₑ + allowance (2 * energyK a γ A T) γ < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.mpr eNorm_ne_top),
      lt_top_iff_ne_top.mpr (allowance_finite (ENNReal.mul_ne_top (by norm_num)
        (energyK_ne a hV hγ hg.le T)) hγ.le hg)⟩
  refine lt_of_le_of_lt (le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (u := atTop) hm).trans
    ((liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall
      (energy_bound_uniform ha hV hξ hγ hg hx T)))))) hfin
  filter_upwards [hu] with ω hw
  have he : MemLp (slice (diff u 0) ω) 2 (Clock.spaceTime T) := by
    rw [spaceTime_eq]
    refine (hw.1.restrict _).ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p h
    simp [field,indicator_of_mem h,slice,diff]
  have hz := he.eLpNorm_lt_top
  rw [norm_energy hp] at hz
  have ht : pathEnergy (diff u 0) T ω ≠ ∞ := by
    intro hh
    rw [hh,ENNReal.top_rpow_of_pos (by norm_num)] at hz
    exact lt_irrefl _ hz
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt ht
  refine le_liminf_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop n] with j hj
  have hs : (T : WithTop ℝ≥0) ≤ energyStop (diff u 0) j ω := by
    rw [← not_lt,energyStop_lt_iff]
    rintro ⟨s,hst,hl⟩
    exact hn.not_ge ((Nat.cast_le.mpr hj).trans (hl.le.trans (pathEnergy_mono _ _ hst.le)))
  refine le_of_eq (eLpNorm_congr_ae ?_)
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p h
  have h₁ := Real.toNNReal_pos.mpr h.1
  have h₂ := (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr h.2)).trans hs
  simp only [slice,stopField,ite_eq_left (And.intro h₁ h₂)]

end Unified.Local16.Single
