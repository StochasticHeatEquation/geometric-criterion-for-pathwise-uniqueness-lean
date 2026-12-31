import Unified.Gaussian
import Unified.ClockNoise
import Unified.ClockOne

open MeasureTheory SheTheorem Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Gaussian
open Unified.Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {γ C : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem energy_core (hγ : 0 ≤ γ) (u : Paths.Field Ω)
    (hu : Paths.PredictableField F.predictable u)
    (ω : Ω) (T : ℝ≥0) (R : ℕ) :
    (∫⁻ p in {p : ℝ × ℝ | |p.2| ≤ (R:ℝ)}, power u (2*γ) ω p ∂spaceTime T) ≤
      pathEnergy (integrand γ u (fun p => test R p.2)) T ω := by
  have hs : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ (R:ℝ)} :=
    measurableSet_le continuous_snd.abs.measurable measurable_const
  rw [← lintegral_indicator hs, spaceTime,
    lintegral_prod _ ((measurable_power hu _ ω).indicator hs).aemeasurable]
  apply lintegral_mono
  intro r
  apply lintegral_mono
  intro y
  dsimp only
  by_cases h : |y| ≤ (R:ℝ)
  · rw [indicator_of_mem (show (r,y) ∈ {p : ℝ × ℝ | |p.2| ≤ (R:ℝ)} from h)]
    have e := rate_power gaussianRate_power (show 0 ≤ 2*γ by positivity) u ω R (r,y)
    simp only [gaussianRate, test_core h, one_mul, Real.one_rpow, ENNReal.ofReal_one,
      mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)] at e
    rw [← e, Real.eNorm_eq_ofReal (sq_nonneg _)]
    simp only [integrand, test_core h, one_mul]
    apply le_of_eq
    congr 1
    ring
  · rw [indicator_of_notMem (show (r,y) ∉ {p : ℝ × ℝ | |p.2| ≤ (R:ℝ)} from h)]
    exact bot_le

def cap (C : ℝ) (T : ℝ≥0) (L : ℕ) := 2 * (L:ℝ) + C * L * T + 1

theorem cap_pos (hC : 0 ≤ C) (T : ℝ≥0) (L : ℕ) : 0 < cap C T L := by
  unfold cap
  positivity

omit m in
theorem noise_lt_cap {T t : ℝ≥0} {L R : ℕ} {ω : Ω} {v : ℝ}
    (hC : 0 ≤ C) (hd : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C)
    (ht : t ≤ T) (h : Below (fun s => X s ω) T L)
    (he : pair (X t ω) (test R) = pair (X 0 ω) (test R) +
      1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), drift X (test R) ω s) + Real.sqrt 2 * v) :
    |v| < cap C T L := by
  have hpair (s : ℝ≥0) (hs : s ≤ T) : |pair (X s ω) (test R)| ≤ L := by
    have hm := h s ⟨bot_le,hs⟩
    rw [← Real.norm_eq_abs]
    have hb : ∀ y, ‖test R y‖ ≤ 1 := fun y => by
      rw [Real.norm_of_nonneg (test_nonneg _ _)]
      exact bump.le_one
    exact (pairing_bound hb _).trans (by simpa using hm.le)
  have hi : |∫ s in Ioc (0:ℝ) (t:ℝ), drift X (test R) ω s| ≤ C * L * T := by
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top ?_).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ C * L))
    · intro s hs
      have hs' := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
      exact (pairing_bound hd _).trans (mul_le_mul_of_nonneg_left
        (h _ ⟨bot_le,hs'⟩).le hC)
    · rw [Real.volume_real_Ioc_of_le (show (0:ℝ) ≤ (t:ℝ) from t.val_nonneg), sub_zero]
      exact ht
  have hv : |v| ≤ |Real.sqrt 2 * v| := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))
  apply hv.trans_lt
  have h0 := abs_le.mp (hpair 0 bot_le)
  have h1 := abs_le.mp (hpair t ht)
  have hi' := abs_le.mp hi
  unfold cap
  have hp : 0 ≤ C * L * (T:ℝ) := by positivity
  apply abs_lt.mpr
  constructor <;> linarith
end Unified.Gaussian
