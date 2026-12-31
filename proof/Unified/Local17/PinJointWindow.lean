/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Joint/Window.lean. -/
import Unified.Local17.PinJointGaussianIncrement
import Unified.Local17.PinSHEClosedConditionalNoiseClock

open MeasureTheory Filter Set Unified Translation G17Closed.Conditional
open scoped NNReal ENNReal
noncomputable section
namespace G17Closed.Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α γ t q : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

def incrementIntegrand (u : Paths.Field Ω) (γ t x z s : ℝ) (ω : Ω) (y : ℝ) :=
  difference (t-s) x z y * (u s.toNNReal ω y : ℝ)^γ

omit [IsProbabilityMeasure P] in
theorem increment_energy (path : Paths.PathData P F α μ X u) (ha : 0 < α) (hg : 0 < γ)
    (x z : ℝ) (ω : Ω) :
    energy α 0 t (incrementIntegrand u γ t x z) ω = incrementClock u α γ t x z ω := by
  have hu : Measurable (fun p : ℝ × ℝ => u p.1.toNNReal ω p.2) :=
    (predictable_measurable F path.predictable).comp
      (show Measurable (fun p : ℝ × ℝ => ((p.1.toNNReal,ω),p.2)) by fun_prop)
  unfold incrementClock boxMeasure
  rw [lintegral_prod _ (show Measurable (fun p : ℝ × ℝ =>
    kernelPower α t x z p * (u p.1.toNNReal ω p.2 : ℝ≥0∞)^(α*γ)) from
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

theorem increment_moment_of_windows (path : Paths.PathData P F α μ X u)
    (ha : 0 < α) (hg : 0 < γ) (ht : 0 < t) (hq : 0 < q)
    (S : ℝ → Ω → ℝ) (M : ℝ → ℝ → ℝ → Ω → ℝ)
    (hm : ∀ x z, Measurable (maximum 0 t (M x z)))
    (he : ∀ x z, ∀ᵐ ω ∂P, S x ω - S z ω = M x z t ω - M x z 0 ω)
    (hs : ∀ x, AEStronglyMeasurable (S x) P)
    (hf : ∀ x z, ∀ᵐ ω ∂P, incrementClock u α γ t x z ω < ∞)
    {K : ℝ≥0∞}
    (inputs : ∀ x z, WindowInputs P {G | MeasurableSet[F 0] G} (maximum 0 t (M x z))
      (incrementClock u α γ t x z) α q K) :
    IncrementMoment P u α γ t q (K^(1/q : ℝ)).toReal S := by
  intro x z
  have hu : Measurable (fun p : Ω × ℝ × ℝ => u p.2.1.toNNReal p.1 p.2.2) :=
    (predictable_measurable F path.predictable).comp
      (show Measurable (fun p : Ω × ℝ × ℝ => ((p.2.1.toNNReal,p.1),p.2.2)) by fun_prop)
  have hA : Measurable (incrementClock u α γ t x z) :=
    (((measurable_kernelPower α t x z).comp measurable_snd).mul
      (hu.coe_nnreal_ennreal.pow_const (α*γ))).lintegral_prod_right
  have eq : energy α 0 t (incrementIntegrand u γ t x z) = incrementClock u α γ t x z :=
    funext (increment_energy path ha hg x z)
  obtain ⟨hk,hb,_⟩ := noise_clock_window P (F 0) (F.le _) le_rfl ht.le
    (incrementIntegrand u γ t x z) (M x z) (by rw [eq]; exact hf x z) (hm x z)
    (by rw [eq]; exact hA) (K:=K) (α:=α) (q:=q) (by rw [eq]; exact inputs x z)
  rw [eq] at hb
  have hp : 0 < 1/q := by positivity
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (f:=fun ω => S x ω - S z ω) (ENNReal.ofReal_pos.mpr hq).ne'
      ENNReal.ofReal_ne_top ((hs x).sub (hs z)), ENNReal.toReal_ofReal hq.le,
      ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hp.le hk.ne),
      ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  apply ENNReal.rpow_le_rpow _ hp.le
  apply le_trans _ hb
  apply lintegral_mono_ae
  filter_upwards [he x z] with ω hw
  rw [hw]
  exact ENNReal.rpow_le_rpow (le_iSup₂_of_le t (show t ∈ Icc 0 t from ⟨ht.le,le_rfl⟩) le_rfl) hq.le

end G17Closed.Joint
