import Unified.Local16.SmallJump

/-!
Jump part of the proposed short-spatial-control-proof, candidates.diff
(f286a45f, lines 6171ff). We use real marks extended by zero off (0,l],
and keep the sign of A. The test multiplier matches Stable.markField.
-/

open MeasureTheory Set Filter Unified.Stable
open scoped Topology ENNReal

noncomputable section
namespace Unified.Local16

variable (a : Index) {δ N γ K l A u z : ℝ}

/-- The height cutoff includes equality. -/
def amplitude (δ N γ A u : ℝ) : ℝ :=
  if u ≤ N then A * u ^ (1 - γ) / δ else 0

def bound (δ N γ K : ℝ) : ℝ := K * N ^ (1 - γ) / δ

def tilt (a : Index) (δ N γ l A u : ℝ) : ℝ → ℝ :=
  (Ioc 0 l).indicator fun z => z * amplitude δ N γ A u / smallMoment a l

/-- Recover the unfactored formula on the support of the stable measure. -/
theorem tilt_source (δ N γ l A u : ℝ) (hz : 0 < z) :
    tilt a δ N γ l A u z =
      (if z ≤ l then z else 0) * A / (δ * smallMoment a l) * u ^ (1 - γ) *
        (if u ≤ N then 1 else 0) := by
  by_cases h : z ≤ l <;> by_cases hu : u ≤ N <;>
    simp [tilt, indicator, mem_Ioc, hz, h, amplitude, hu, div_eq_mul_inv]
  ring

theorem bound_nonneg (hδ : 0 < δ) (hN : 0 ≤ N) (γ : ℝ) (hK : 0 ≤ K) :
    0 ≤ bound δ N γ K :=
  div_nonneg (mul_nonneg hK (Real.rpow_nonneg hN _)) hδ.le

theorem amplitude_le (hδ : 0 < δ) (hN : 0 ≤ N) (hγ : γ < 1)
    (hA : |A| ≤ K) (hu : 0 ≤ u) :
    |amplitude δ N γ A u| ≤ bound δ N γ K := by
  unfold amplitude
  split_ifs with h
  · rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_nonneg (Real.rpow_nonneg hu _)]
    exact div_le_div_of_nonneg_right (mul_le_mul hA
      (Real.rpow_le_rpow hu h (sub_nonneg.mpr hγ.le)) (Real.rpow_nonneg hu _)
      ((abs_nonneg _).trans hA)) hδ.le
  · rw [abs_zero]
    exact bound_nonneg hδ hN γ ((abs_nonneg _).trans hA)

theorem tilt_le (hδ : 0 < δ) (hN : 0 ≤ N) (hγ : γ < 1)
    (hl : 0 < l) (hA : |A| ≤ K) (hu : 0 ≤ u) (z : ℝ) :
    |tilt a δ N γ l A u z| ≤ l / smallMoment a l * bound δ N γ K := by
  have hm := smallMoment_pos a hl
  have hb := bound_nonneg hδ hN γ ((abs_nonneg _).trans hA)
  unfold tilt
  by_cases hz : z ∈ Ioc 0 l
  · rw [indicator_of_mem hz, abs_div, abs_mul, abs_of_pos hz.1, abs_of_pos hm,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hz.2 (amplitude_le hδ hN hγ hA hu) (abs_nonneg _) hl.le) hm.le
  · rw [indicator_of_notMem hz, abs_zero]
    exact mul_nonneg (div_nonneg hl.le hm.le) hb

/-- A single choice of l works simultaneously for every admissible signed
control, every height and every mark. In particular l need not depend on a path. -/
theorem eventually_half (hδ : 0 < δ) (hN : 0 ≤ N) (hγ : γ < 1) (K : ℝ) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 < l ∧ ∀ A u z : ℝ, |A| ≤ K → 0 ≤ u →
      |tilt a δ N γ l A u z| ≤ 1 / 2 := by
  have ht := (cutoff_ratio_tendsto a).mul_const (bound δ N γ K)
  rw [zero_mul] at ht
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 2))] with l hl hs
  exact ⟨hl, fun _ _ z hA hu => (tilt_le a hδ hN hγ hl hA hu z).trans (le_of_lt hs)⟩

theorem factor_bounds {g : ℝ} (hg : |g| ≤ 1 / 2) :
    1 / 2 ≤ 1 + g ∧ 1 + g ≤ 3 / 2 := by
  obtain ⟨hm, hp⟩ := abs_le.mp hg
  constructor <;> linarith

/-- Integrability and exact value together prevent use of the default
value of the Bochner integral for nonintegrable functions. -/
theorem square_mark (hl : 0 < l) (δ N γ A u : ℝ) :
    Integrable (fun z => tilt a δ N γ l A u z ^ 2) (marks a) ∧
    (∫ z, tilt a δ N γ l A u z ^ 2 ∂marks a) =
      amplitude δ N γ A u ^ 2 / smallMoment a l := by
  have e : (fun z => tilt a δ N γ l A u z ^ 2) =
      (Ioc 0 l).indicator (fun z : ℝ =>
        z ^ 2 * (amplitude δ N γ A u / smallMoment a l) ^ 2) := by
    funext z
    by_cases hz : z ∈ Ioc 0 l <;> simp [tilt, hz, mul_div_assoc, mul_pow]
  rw [e, integrable_indicator_iff measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    integral_mul_const]
  refine ⟨Integrable.mul_const (smallMoment_integrable a hl) _, ?_⟩
  change smallMoment a l * _ = _
  have hm := (smallMoment_pos a hl).ne'
  field_simp

theorem square_mark_le (hδ : 0 < δ) (hN : 0 ≤ N) (hγ : γ < 1)
    (hl : 0 < l) (hA : |A| ≤ K) (hu : 0 ≤ u) :
    (∫ z, tilt a δ N γ l A u z ^ 2 ∂marks a) ≤
      bound δ N γ K ^ 2 / smallMoment a l := by
  rw [(square_mark a hl δ N γ A u).2, ← sq_abs (amplitude δ N γ A u)]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (amplitude_le hδ hN hγ hA hu) 2)
    (smallMoment_pos a hl).le

/-- No division by u. The real-power cancellation also holds at height zero. -/
theorem amplitude_drift (δ N γ A : ℝ) (hu : 0 ≤ u) :
    u ^ γ * amplitude δ N γ A u = if u ≤ N then A * u / δ else 0 := by
  unfold amplitude
  split_ifs
  · have h : u ^ γ * u ^ (1 - γ) = u := by
      rw [← Real.rpow_add' hu (by linarith : γ + (1 - γ) ≠ 0),
        show γ + (1 - γ) = 1 by ring, Real.rpow_one]
    rw [← mul_div_assoc, mul_left_comm, h]
  · exact mul_zero _

/-- Compensator correction for the signed test f. Only the product is
integrated. Neither the absolute first small-mark moment nor ∫ g is required. -/
theorem drift_mark (hl : 0 < l) (δ N γ A f : ℝ) (hu : 0 ≤ u) :
    Integrable (fun z => f * u ^ γ * max z 0 * tilt a δ N γ l A u z) (marks a) ∧
    (∫ z, f * u ^ γ * max z 0 * tilt a δ N γ l A u z ∂marks a) =
      f * (if u ≤ N then A * u / δ else 0) := by
  have e : (fun z => f * u ^ γ * max z 0 * tilt a δ N γ l A u z) =
      (Ioc 0 l).indicator (fun z : ℝ =>
        z ^ 2 * (f * (u ^ γ * amplitude δ N γ A u) / smallMoment a l)) := by
    funext z
    by_cases hz : z ∈ Ioc 0 l
    · rw [tilt, indicator_of_mem hz, indicator_of_mem hz, max_eq_left hz.1.le]
      ring
    · simp [tilt, hz]
  rw [e, integrable_indicator_iff measurableSet_Ioc, integral_indicator measurableSet_Ioc,
    integral_mul_const, amplitude_drift δ N γ A hu]
  refine ⟨Integrable.mul_const (smallMoment_integrable a hl) _, ?_⟩
  change smallMoment a l * _ = _
  exact mul_div_cancel₀ _ (smallMoment_pos a hl).ne'

end Unified.Local16
