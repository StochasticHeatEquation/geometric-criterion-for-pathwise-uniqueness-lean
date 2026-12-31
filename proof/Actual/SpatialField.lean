import Actual.SpatialClock
import Actual.FromLaw
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild Unified.Translation SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual.Regularity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {T : ℝ≥0} {γ a t q H : ℝ} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

omit [IsProbabilityMeasure P] in
theorem increment_energy (path : Paths.WeakData P F a μ X u) (ha : 0 < a) (hg : 0 < γ)
    (x z : ℝ) (ω : Ω) :
    energy a 0 t (incrementIntegrand u γ t x z) ω = incrementClock u a γ t x z ω := by
  have hu : Measurable (fun p : ℝ × ℝ => u p.1.toNNReal ω p.2) :=
    (predictable_measurable F path.predictable).comp
      (show Measurable (fun p : ℝ × ℝ => ((p.1.toNNReal,ω),p.2)) by fun_prop)
  unfold incrementClock boxMeasure
  rw [lintegral_prod _ (show Measurable (fun p : ℝ × ℝ =>
    kernelPower a t x z p * (u p.1.toNNReal ω p.2 : ℝ≥0∞)^(a*γ)) from
      (measurable_kernelPower _ _ _ _).mul (hu.coe_nnreal_ennreal.pow_const _)).aemeasurable]
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro y
  simp only [incrementIntegrand, Real.eNorm_eq_ofReal_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _),kernelPower]
  rw [ENNReal.ofReal_mul (abs_nonneg _),ENNReal.mul_rpow_of_nonneg _ _ ha.le,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ha.le,← ENNReal.ofReal_rpow_of_nonneg
      (NNReal.coe_nonneg _) hg.le, ENNReal.ofReal_coe_nnreal,← ENNReal.rpow_mul,mul_comm γ]

def delta (u : Paths.Field Ω) (γ : ℝ) (T : ℝ≥0) (x z : ℝ) :=
  probe u γ T x T - probe u γ T z T

omit [IsProbabilityMeasure P] in
theorem delta_pred (hv : Paths.PredictableField F.predictable u) (γ : ℝ) (T : ℝ≥0) (x z : ℝ) :
    Tail.Pred F (delta u γ T x z) :=
  Measurable.sub (Gaussian.predictable_integrand hv γ (terminal_meas T x))
    (Gaussian.predictable_integrand hv γ (terminal_meas T z))

omit [IsProbabilityMeasure P] in
theorem delta_clock (path : Paths.WeakData P F a μ X u) (ha : 0 < a) (hg : 0 < γ)
    (x z : ℝ) (T : ℝ≥0) :
    Tail.clock a 0 T (delta u γ T x z) = incrementClock u a γ T x z := by
  funext ω
  rw [← increment_energy path ha hg]
  unfold Tail.clock energy
  rw [NNReal.coe_zero]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hm : s.toNNReal ∈ Ioc 0 T := ⟨Real.toNNReal_pos.mpr hs.1,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
  apply lintegral_congr
  intro y
  simp only [delta,Pi.sub_apply,probe,Gaussian.integrand,onTime,indicator_of_mem hm,MildKernel.φ,
    incrementIntegrand,difference,Real.coe_toNNReal _ hs.1.le,sub_mul]

def noisePart (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (ht : 0 < T) (x : ℝ) (ω : Ω) :=
  (profile X ht x ω : ℝ) - HeatStart.evolve μ T x

omit [IsProbabilityMeasure P] in
theorem noise_meas (ha : Adapted F X) (ht : 0 < T) (x : ℝ) :
    Measurable (noisePart μ X ht x) := by
  have hh : Measurable (Function.uncurry (profile X ht)) :=
    (profile_measurable ha ht).mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  exact (NNReal.continuous_coe.measurable.comp (hh.comp
    (measurable_const.prodMk measurable_id))).sub measurable_const

variable {M : ℝ≥0 → Ω → ℝ} {G : ℝ≥0 → Ω → ℝ → ℝ} {K : ℝ≥0∞} {Y : Ω → ℝ}

theorem terminal_moment (hq : 0 < q) (hp : Tail.Pred F G)
    (hf : ∀ᵐ ω ∂P, Tail.clock a 0 T G ω ≠ ∞)
    (hm : Adapted F M) (hc : ∀ ω, IsCadlag (fun s => M s ω))
    (hw : WindowInputs P {A | MeasurableSet[F 0] A}
      (Tail.maximum 0 T M) (Tail.clock a 0 T G) a q K)
    (hy : Measurable Y) (he : ∀ᵐ ω ∂P, Y ω = M T ω - M 0 ω) :
    eLpNorm Y (ENNReal.ofReal q) P ≤ ENNReal.ofReal (K^(1/q:ℝ)).toReal *
      (∫⁻ ω, Tail.clock a 0 T G ω ^ (q/a) ∂P) ^ (1/q:ℝ) := by
  obtain ⟨hk,hb,_⟩ := noise_clock_window (α:=a) (q:=q) P (F 0) (F.le _)
    (NNReal.coe_nonneg 0) (NNReal.coe_le_coe.mpr (show (0:ℝ≥0) ≤ T from bot_le))
    (fun s => G s.toNNReal) (fun s => M s.toNNReal) (hf.mono fun _ h => h.lt_top)
    (Tail.maximum_meas hm hc 0 T) (hp.clock a 0 T) hw
  have hh : 0 < 1/q := by positivity
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hy.aestronglyMeasurable,ENNReal.toReal_ofReal hq.le,
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hh.le hk.ne),← ENNReal.mul_rpow_of_nonneg _ _ hh.le]
  apply ENNReal.rpow_le_rpow _ hh.le
  apply le_trans _ hb
  apply lintegral_mono_ae
  filter_upwards [he] with ω hw'
  rw [hw']
  apply ENNReal.rpow_le_rpow _ hq.le
  exact le_iSup₂_of_le T (show T ∈ Icc 0 T from ⟨bot_le,le_rfl⟩) (by simp)

end SHEClosed.Actual.Regularity
