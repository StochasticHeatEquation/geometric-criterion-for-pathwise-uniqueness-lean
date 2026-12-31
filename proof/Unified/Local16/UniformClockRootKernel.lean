import Unified.Local16.UniformClockRootEstimate
import Unified.ConvIntegrand
import Unified.ConvPair

noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Unified.Conv
namespace Unified.Local16.ClockRoot
open RootAux

variable {Ω : Type*} {T : ℝ≥0} {a γ : ℝ} {v : Paths.Field Ω} {m : ℝ≥0∞}

def input (T : ℝ≥0) (a : ℝ) (v : Paths.Field Ω) (m : ℝ≥0∞)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) : Conv.Space :=
  if 0 < s ∧ s ≤ hit T a v m ω then Conv.integrand T 1 v s ω y else 0

def U (T : ℝ≥0) (μ : FiniteMeasure ℝ) (N : ℝ≥0 → Ω → Conv.Space) (ω : Ω) :=
  Conv.init T μ + N T ω

theorem init_bound (T : ℝ≥0) (μ : FiniteMeasure ℝ) :
    ‖Conv.init T μ‖ₑ ≤ heatRadius T * μ.toMeasure univ := by
  rw [Conv.init]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simpa only [lintegral_const] using lintegral_mono (μ:=μ.toMeasure) (atom_bound T 0)

theorem atom_energy (ha : 0 < a) (T s : ℝ≥0) (ω : Ω) (y : ℝ) :
    ‖Conv.integrand T 1 v s ω y‖ₑ ^ a ≤ heatRadius T ^ a * (v s ω y : ℝ≥0∞)^a := by
  rw [Conv.integrand,Real.rpow_one,← ofReal_norm,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (NNReal.coe_nonneg _),ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal,ofReal_norm,mul_comm,ENNReal.mul_rpow_of_nonneg _ _ ha.le]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (atom_bound _ _ _) ha.le) _

variable [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}

theorem stopped_energy (ha : 0 < a) (hv : Paths.PredictableField F.predictable v) (ω : Ω) :
    Tail.clock a 0 T (input T a v m) ω ≤ heatRadius T ^ a * B T a v m ω := by
  have hk := ENNReal.rpow_ne_top_of_nonneg ha.le (radius_fin T)
  let d := hit T a v m ω
  have ht : d ≤ T := hit_le ω
  unfold Tail.clock
  rw [NNReal.coe_zero]
  have eq : (∫⁻ s in Ioc (0:ℝ) T, ∫⁻ y, ‖input T a v m s.toNNReal ω y‖ₑ ^ a) =
      ∫⁻ s in Ioc (0:ℝ) d, ∫⁻ y, ‖Conv.integrand T 1 v s.toNNReal ω y‖ₑ ^ a := by
    rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro s
    by_cases hs : s ∈ Ioc (0:ℝ) (d:ℝ)
    · have h1 : s ∈ Ioc (0:ℝ) (T:ℝ) := ⟨hs.1,hs.2.trans (NNReal.coe_le_coe.mpr ht)⟩
      have h2 : 0 < s.toNNReal ∧ s.toNNReal ≤ hit T a v m ω :=
        ⟨Real.toNNReal_pos.mpr hs.1,Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
      simp only [indicator_of_mem hs, indicator_of_mem h1, input, ite_eq_left h2]
    rw [indicator_of_notMem hs]
    by_cases hs' : s ∈ Ioc (0:ℝ) (T:ℝ)
    · have h2 : ¬ (0 < s.toNNReal ∧ s.toNNReal ≤ hit T a v m ω) :=
        fun H => hs ⟨hs'.1, Real.toNNReal_le_iff_le_coe.mp H.2⟩
      simp only [indicator_of_mem hs', input, ite_eq_right h2, eNorm_zero, ENNReal.zero_rpow_of_pos ha,
        lintegral_zero]
    rw [indicator_of_notMem hs']
  rw [eq, B, accrued, Clock.spaceTime, lintegral_prod _ (Clock.measurable_power hv a ω).aemeasurable]
  rw [← lintegral_const_mul' _ _ hk]
  apply lintegral_mono
  intro s
  dsimp only
  rw [← lintegral_const_mul' _ _ hk]
  exact lintegral_mono (atom_energy ha T s.toNNReal ω)

theorem stopped_energy_finite (ha : 0 < a) (hv : Paths.PredictableField F.predictable v) (hm : m ≠ ∞) (ω : Ω) :
    Tail.clock a 0 T (input T a v m) ω ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha.le (radius_fin T))
    (ne_top_of_le_ne_top hm (cap_B ω))) (stopped_energy ha hv ω)

theorem stopped_root (ha : 0 < a) (hv : Paths.PredictableField F.predictable v) (ω : Ω) :
    Tail.clock a 0 T (input T a v m) ω ^ (1/a:ℝ) ≤
      heatRadius T * B T a v m ω ^ (1/a:ℝ) := by
  refine (ENNReal.rpow_le_rpow (stopped_energy ha hv ω) (by positivity : 0 ≤ 1/a)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,one_div,
    mul_inv_cancel₀ ha.ne',ENNReal.rpow_one]

variable {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → Conv.Space}

theorem input_pred [F.IsRightContinuous] (hv : Paths.PredictableField F.predictable v) :
    Tail.Pred F (input T a v m) := by
  have hs := hit_stop (T:=T) (a:=a) (m:=m) hv
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hset := predictable_stochasticInterval hs
  simp only [WithTop.coe_le_coe] at hset
  exact Measurable.ite (measurable_fst (β:=ℝ) hset) (Conv.integrand_pred hv T 1) measurable_const

theorem U_meas (hn : Adapted F N) (T : ℝ≥0) (μ : FiniteMeasure ℝ) :
    Measurable (U T μ N) :=
  measurable_const.add ((hn T).mono (F.le T) le_rfl)

theorem triangle (μ : FiniteMeasure ℝ) (N : ℝ≥0 → Ω → Conv.Space) (T : ℝ≥0) :
    R P (U T μ N) ≤ heatRadius T * μ.toMeasure univ + ∫⁻ ω, ‖N T ω‖ₑ ∂P := by
  refine (lintegral_mono fun ω => eNorm_add_le (Conv.init T μ) (N T ω)).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
  exact add_le_add (init_bound T μ) le_rfl

end Unified.Local16.ClockRoot
