import Unified.CoupleRecovery
import Unified.ConvMild

/-! Energy stops for the difference of left densities. -/
open MeasureTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Couple.Lip
open Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T r t : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    {u v : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {M N L : ℝ≥0 → Ω → Space}

def diff (u v : Paths.Field Ω) (s : ℝ≥0) (ω : Ω) (y : ℝ) : ℝ :=
  (u s ω y : ℝ) - v s ω y

def slice {E : Type*} (H : ℝ≥0 → Ω → ℝ → E) (ω : Ω) (p : ℝ × ℝ) :=
  H p.1.toNNReal ω p.2

def error (τ : Ω → WithTop ℝ≥0) (u v : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) :=
  eLpNorm (slice (stopField τ (diff u v)) ω) 2 (Clock.spaceTime T)

theorem diff_pred (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) : PredictableField F (diff u v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact (NNReal.continuous_coe.measurable.comp hu).sub
    (NNReal.continuous_coe.measurable.comp hv)

theorem slice_meas {E : Type*} [MeasurableSpace E] {H : ℝ≥0 → Ω → ℝ → E}
    (h : Tail.Pred F H) (ω : Ω) : Measurable (slice H ω) := by
  have hm := Measurable.mono h (MeasurableSpace.prod_mono
    (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  exact hm.comp (((measurable_real_toNNReal.comp measurable_fst).prodMk
    measurable_const).prodMk measurable_snd)

theorem norm_energy {H : ℝ≥0 → Ω → ℝ → ℝ} (h : PredictableField F H)
    (T : ℝ≥0) (ω : Ω) :
    eLpNorm (slice H ω) 2 (Clock.spaceTime T) = pathEnergy H T ω ^ (1 / 2 : ℝ) := by
  have hm := slice_meas (show Tail.Pred F H from h) ω
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hm.aestronglyMeasurable, Clock.spaceTime, lintegral_prod _
      (hm.eNorm.pow_const _).aemeasurable]
  simp only [pathEnergy, spatialEnergy, slice, ENNReal.toReal_ofNat,
    ENNReal.rpow_ofNat,eNorm_pow]

theorem error_meas (hτ : IsStoppingTime F τ) (h : PredictableField F (diff u v))
    (T : ℝ≥0) : Measurable (error τ u v T) := by
  change Measurable (fun ω => error τ u v T ω)
  simp only [error,norm_energy (h.stopField hτ)]
  exact (((h.stopField hτ).measurable_pathEnergy T).mono (F.le _) le_rfl).pow_const _

omit m in
theorem energy_bound (H : ℝ≥0 → Ω → ℝ → ℝ) (n : ℕ) (T : ℝ≥0) (ω : Ω) :
    pathEnergy (stopField (energyStop H n) H) T ω ≤ n := by
  refine le_trans ?_ (stopped_pathEnergy_le H n ω)
  unfold pathEnergy spatialEnergy
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := Ioc (0:ℝ) T)) (le_refl _))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp only [zeroExtendField, ite_eq_left hs.1.le,le_refl]

theorem error_finite [F.IsRightContinuous] [IsProbabilityMeasure P]
    (h : PredictableField F (diff u v)) (n : ℕ) (T : ℝ≥0) :
    (∫⁻ ω, error (energyStop (diff u v) n) u v T ω ∂P) ≠ ∞ := by
  have hb : ∀ ω, error (energyStop (diff u v) n) u v T ω ≤ (n : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    intro ω
    rw [error, norm_energy (h.stopField (h.isStoppingTime_energyStop n))]
    exact ENNReal.rpow_le_rpow (energy_bound _ _ _ _) (by norm_num)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hb)
  rw [lintegral_const,measure_univ,mul_one]
  exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by finiteness)).ne

omit m in
theorem difference_mem {ω : Ω} (hu : Represents T μ u M ω) (hv : Represents T μ v N ω) :
    MemLp (slice (diff u v) ω) 2 (Clock.spaceTime T) := by
  rw [spaceTime_eq]
  refine ((hu.1.sub hv.1).restrict _).ae_eq ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  simp only [Pi.sub_apply,field,indicator_of_mem hp]
  rfl

theorem unstop [F.IsRightContinuous] (h : PredictableField F (diff u v))
    (hf : ∀ᵐ ω ∂P, MemLp (slice (diff u v) ω) 2 (Clock.spaceTime T))
    (hz : ∀ n, (∫⁻ ω, error (energyStop (diff u v) n) u v T ω ∂P) = 0) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, u p.1.toNNReal ω p.2 = v p.1.toNNReal ω p.2 := by
  have ha := ae_all_iff.mpr (fun n =>
    (lintegral_eq_zero_iff (error_meas (h.isStoppingTime_energyStop n) h T)).mp (hz n))
  filter_upwards [hf,ha] with ω hw hw'
  have he := hw.eLpNorm_lt_top
  rw [norm_energy h] at he
  have ht : pathEnergy (diff u v) T ω ≠ ∞ := by
    intro hh
    rw [hh, ENNReal.top_rpow_of_pos (by norm_num)] at he
    exact lt_irrefl _ he
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt ht
  have hs : (T : WithTop ℝ≥0) ≤ energyStop (diff u v) n ω := by
    rw [← not_lt, energyStop_lt_iff]
    rintro ⟨s,hst,hl⟩
    exact hn.not_ge (hl.le.trans (pathEnergy_mono _ _ hst.le))
  have hae := (eLpNorm_eq_zero_iff (p := 2) (by norm_num)
    (f := slice (stopField (energyStop (diff u v) n) (diff u v)) ω)
    (μ := Clock.spaceTime T)).mp (hw' n)
  rw [spaceTime_eq] at hae ⊢
  filter_upwards [hae, ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp hp'
  have h1 : 0 < p.1.toNNReal := Real.toNNReal_pos.mpr hp'.1
  have h2 := (WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hp'.2)).trans hs
  simp only [slice,stopField,ite_eq_left (And.intro h1 h2),diff,Pi.zero_apply,sub_eq_zero] at hp
  exact NNReal.eq hp

end Unified.Couple.Lip
