import Unified.Gaussian
import SheTheorem.HeatKernel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Linarith

/-! v8 zoom-boundary-hits-proof, lines 65–72. The output uses the common
tolerance in Local17.Physical.zoomAccess and a measurable O as needed by
Local19.many_pair_bind. This extends the one-test neighbourhood in
Local18.TargetAccess to signed test vectors and general finite targets. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped ContDiff Topology

namespace Unified.Local19
local notation "FM" => FiniteMeasure ℝ
local notation "W" => heatKernel 128

/-- Strict error control on a finite-test neighbourhood of a nonzero target.
The untruncated tests only need decay relative to the wide Gaussian at infinity.
The single additional pairing bounds the tails without controlling total mass. -/
theorem weighted_test_neighbourhood {m : ℕ} (π : {μ : FM // μ ≠ 0})
    (f : Fin m → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (tail : ∀ i, Tendsto (fun x => |f i x| / W x) (cocompact ℝ) (𝓝 0))
    (err : (Fin m → ℝ) → ℝ)
    (hc : ContinuousAt err (fun i => Gaussian.pair π.val (f i)))
    (small : err (fun i => Gaussian.pair π.val (f i)) < 1/4) :
    ∃ (g : Fin m → ℝ → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ (∀ i, Gaussian.IsTest (g i)) ∧
      let O : Set FM := {μ | |Gaussian.pair μ W - Gaussian.pair π.val W| < δ ∧
        ∀ i, |Gaussian.pair μ (g i) - Gaussian.pair π.val (g i)| < δ}
      MeasurableSet O ∧ π.val ∈ O ∧ ∀ μ ∈ O,
        Gaussian.pair μ W < Gaussian.pair π.val W + 1 ∧
        err (fun i => Gaussian.pair μ (f i)) < 1/2 := by
  have hsmall : err (fun i => Gaussian.pair π.val (f i)) < 1/2 := by linarith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds (Iio_mem_nhds hsmall))
  let M := Gaussian.pair π.val W + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos
    (integral_nonneg (fun x => heatKernel_nonneg 128 x)) zero_lt_one
  let κ := (ε / 4) / M
  have hκ : 0 < κ := div_pos (by positivity) hM
  have htail : ∀ᶠ x in cocompact ℝ, ∀ i, |f i x| / W x < κ :=
    eventually_all.mpr fun i => (tail i).eventually (gt_mem_nhds hκ)
  obtain ⟨s, hs, haway⟩ := mem_cocompact.mp htail
  obtain ⟨R, hR, hbox⟩ := hs.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  let χ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, lt_add_one R⟩
  let g (i : Fin m) (x : ℝ) := χ x * f i x
  have hg (i : Fin m) : Gaussian.IsTest (g i) :=
    ⟨χ.contDiff.mul (hf i), χ.hasCompactSupport.mul_right (f' := f i)⟩
  have hw : Continuous W := continuous_heatKernel (by norm_num)
  have hwint (μ : FM) : Integrable W (μ : Measure ℝ) := by
    refine (integrable_const (W 0)).mono' hw.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg _ _)]
    exact heatKernel_le_at_zero (by norm_num) x
  have hdiff (i : Fin m) (x : ℝ) : |f i x - g i x| ≤ κ * W x := by
    by_cases hx : x ∈ s
    · rw [show g i x = f i x by
        unfold g
        rw [χ.one_of_mem_closedBall (hbox hx), one_mul], sub_self, abs_zero]
      exact mul_nonneg hκ.le (heatKernel_nonneg _ _)
    have h := (div_lt_iff₀ (heatKernel_pos (by norm_num : (0 : ℝ) < 128) x)).mp
      (haway (show x ∈ sᶜ from hx) i)
    unfold g
    rw [← one_sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr χ.le_one)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ χ.nonneg)).trans h.le
  have close (μ : FM) (hμ : Gaussian.pair μ W ≤ M) (i : Fin m) :
      |Gaussian.pair μ (f i) - Gaussian.pair μ (g i)| ≤ ε/4 := by
    have hi := (hwint μ).const_mul κ
    have hd : Integrable (fun x => f i x - g i x) (μ : Measure ℝ) := by
      apply hi.mono' (((hf i).continuous.sub (hg i).1.continuous).aestronglyMeasurable)
      exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hdiff i x
    have hgi : Integrable (g i) (μ : Measure ℝ) :=
      (hg i).1.continuous.integrable_of_hasCompactSupport (hg i).2
    have hfi : Integrable (f i) (μ : Measure ℝ) := by
      simpa only [sub_add_cancel] using
        (show Integrable (f i - g i + g i) (μ : Measure ℝ) from hd.add hgi)
    unfold Gaussian.pair
    rw [← integral_sub hfi hgi]
    refine abs_integral_le_integral_abs.trans ((integral_mono hd.abs hi (hdiff i)).trans ?_)
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hμ hκ.le).trans_eq (div_mul_cancel₀ _ hM.ne')
  let δ := min 1 (ε/4)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨g, δ, hδ, min_le_left _ _, hg, ?_⟩
  have hm (u : ℝ → ℝ) (hu : Continuous u) :
      MeasurableSet {μ : FM | |Gaussian.pair μ u - Gaussian.pair π.val u| < δ} := by
    let k : Kernel FM ℝ := ⟨fun μ => (μ : Measure ℝ), measurable_subtypeVal⟩
    have hme : Measurable (fun μ : FM => Gaussian.pair μ u) :=
      (hu.stronglyMeasurable.integral_kernel (κ := k)).measurable
    have hm' : Measurable (fun μ : FM => |Gaussian.pair μ u - Gaussian.pair π.val u|) :=
      continuous_abs.measurable.comp (hme.sub measurable_const)
    exact measurableSet_lt hm' measurable_const
  refine ⟨?_, ⟨by simpa using hδ, fun i => by simpa using hδ⟩, ?_⟩
  · rw [ofPred_and, ofPred_forall]
    refine (hm W hw).inter ?_
    exact MeasurableSet.iInter fun i => hm _ (hg i).1.continuous
  rintro μ ⟨hweight, htest⟩
  have hμ : Gaussian.pair μ W < M := by
    unfold M
    linarith [(abs_lt.mp hweight).2, show δ ≤ 1 from min_le_left _ _]
  refine ⟨hμ, hball ?_⟩
  apply (dist_pi_lt_iff hε).mpr
  intro i
  rw [Real.dist_eq]
  have h₁ := abs_le.mp (close μ hμ.le i)
  have h₂ := abs_le.mp (close π.val (le_add_of_nonneg_right zero_le_one) i)
  have h₃ := abs_lt.mp (htest i)
  have hd : δ ≤ ε/4 := min_le_right _ _
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Unified.Local19
