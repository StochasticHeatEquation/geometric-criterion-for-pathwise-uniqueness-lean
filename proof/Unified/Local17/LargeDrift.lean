import Unified.Local17.LargeMean
import Unified.Local17.DriverInputs

/-! A sufficient scale condition and a single physical-time deviation
replace all three drift estimates above a common threshold. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def tail26 (K : Law) (b C : ℝ) :=
  ∀ μ : State, (1+Z μ)^26 * down K b μ.val ≤ C

def driftScale (b k : ℝ) :=
  4 ≤ b^(-k) ∧ (4/b^(-k))^8 * priceH b k < b*Real.sqrt b

variable {K : Law} {b k C : ℝ}

theorem tail26_short (tail : tail26 K b C) (μ : State) :
    (1+Z μ)^16 * down K b μ.val ≤ C :=
  (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (zn μ)) (by norm_num : 16 ≤ 26))
    measureReal_nonneg).trans (tail μ)

theorem large_drift [∀ t, IsMarkovKernel (K t)] (hb : b ∈ Ioo (0:ℝ) 1)
    (heat : ∀ μ, heatRead K b μ) (scale : driftScale b k) (tail : tail26 K b C) :
    ∃ R : ℝ, 0 < R ∧ ∀ μ : FM, R < moment μ 1 → ∀ u ∈ Icc (1/8:ℝ) (3/8),
      ∀ m ∈ Icc 8 12, readQ K focus k b (rawWeight u m) μ ≤
        b*Real.sqrt b * rawWeight u m μ := by
  let D := b^(-k)
  let B := priceH b k
  let ε := b*Real.sqrt b - (4/D)^8 * B
  have ep : 0 < ε := sub_pos.mpr scale.2
  let R := max 1 ((B+C)/ε)
  have hr : 1 ≤ R := le_max_left _ _
  refine ⟨R,zero_lt_one.trans_le hr,fun ν high u hu m hm => ?_⟩
  have ne : ν ≠ 0 := by
    intro h
    rw [h,moment_zero] at high
    linarith
  let μ : State := ⟨ν,ne⟩
  have z : R < Z μ := high
  have hz := hr.trans z.le
  have dp : 0 < D := Real.rpow_pos_of_pos hb.1 _
  have q : (1+Z μ)^26 * (full K k b μ.val).real (narrowTail (D*Z μ)) ≤ C := by
    rw [full,Kernel.map_apply _ (focus_meas _ _ _),
      map_measureReal_apply (focus_meas _ _ _) (tail_meas _)]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_)
      (by have := zn μ; positivity)).trans (tail μ)
    intro ξ h
    change moment (focus b k 0 ξ) 1 ≤ D*Z μ/2 at h
    rw [focus_narrow hb.1,mul_div_assoc] at h
    exact le_of_mul_le_mul_left h dp
  have ht : 1+127*b ∈ Icc (1:ℝ) 128 := ⟨by linarith [hb.1],by linarith [hb.2]⟩
  obtain ⟨iy,eq⟩ := wide_short (heat μ.val) hb.1 k
  have e : (∫ ξ, moment ξ 128 ∂full K k b μ.val) ≤ D * Real.sqrt 128 * Y μ := by
    rw [eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (wide_time ht _) dp.le
  have inst : IsProbabilityMeasure (full K k b μ.val) := ⟨full_mass k _ (heat _)⟩
  have a := large_mean scale.1 hz hu hm iy e q
  have w : (B+C)/(1+Z μ) ≤ ε := by
    rw [div_le_iff₀ (by linarith : 0 < 1+Z μ),← div_le_iff₀' ep]
    exact (le_max_right _ _).trans (by linarith : R ≤ 1+Z μ)
  have r : (4/D)^8 * B + (B+C)/(1+Z μ) ≤ b*Real.sqrt b := by
    unfold ε at w
    linarith
  have mw : Measurable (rawWeight u m) := by
    rw [← raw_restore (by linarith [hu.1] : 0 < u)]
    exact restore_meas (measurable_weight my mz u m)
  rw [← full_read mw]
  exact a.trans (mul_le_mul_of_nonneg_right r (weight_pos yp zn u m μ).le)

end Unified.Local17.Physical

#check Unified.Local17.Physical.tail26
#print axioms Unified.Local17.Physical.tail26
#check Unified.Local17.Physical.driftScale
#print axioms Unified.Local17.Physical.driftScale
#check Unified.Local17.Physical.tail26_short
#print axioms Unified.Local17.Physical.tail26_short
#check Unified.Local17.Physical.large_drift
#print axioms Unified.Local17.Physical.large_drift
