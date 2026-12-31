import Unified.Theory09.Cusp
import Unified.Theory09.Density

open MeasureTheory Set Filter Topology Real
noncomputable section
namespace Unified.Theory09

def mollifierLaw (φ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun r => ENNReal.ofReal (φ r))

def dilate (φ : ℝ → ℝ) (η r : ℝ) := η⁻¹ * φ (η⁻¹*r)

variable {φ : ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ r, 0 ≤ φ r) (hi : (∫ r, φ r) = 1)

include hc hk hn hi in
theorem law_prob : IsProbabilityMeasure (mollifierLaw φ) := by
  constructor
  rw [mollifierLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hk)
      (.of_forall hn),hi,ENNReal.ofReal_one]

include hc hn in
theorem dilate_integral {η : ℝ} (he : 0 < η) (g : ℝ → ℝ) :
    (∫ r, dilate φ η r * g r) = ∫ t, g (η*t) ∂mollifierLaw φ := by
  rw [mollifierLaw,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hn _)]
  let F := fun t => φ t * g (η*t)
  have h (r) : dilate φ η r * g r = η⁻¹ * F (η⁻¹*r) := by
    unfold dilate F
    rw [mul_inv_cancel_left₀ he.ne',mul_assoc]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_inv_mul_left F,
    abs_of_pos he,smul_eq_mul,inv_mul_cancel_left₀ he.ne']

include hc hn in
theorem diag_dilate {η : ℝ} (he : 0 < η) (f : ℝ → ℝ) :
    (∫ t, f t * ∫ s, dilate φ η (t-s)*f s) = diagonal (mollifierLaw φ) f η := by
  unfold diagonal
  apply integral_congr_ae
  filter_upwards with t
  congr 1
  have h := dilate_integral hc hn he (fun r => f (t-r))
  let G := fun s => dilate φ η (t-s) * f s
  have H := Measure.integral_comp_mul_left (fun s => G (t+s)) (-1)
  rw [integral_add_left_eq_self] at H
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at H
  change (∫ s, G s) = _
  rw [← H]
  simpa only [G, ← sub_eq_add_neg, sub_sub_cancel] using h

include hc hk hn hi in
theorem stopped_cusp_diagonal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a δ W : ℝ} (x : ℝ) {w : ℝ → ℝ} {z : Ω → ℝ} {u : Ω → ℝ → ℝ}
    (ha : 0 < a) (hd : 0 < δ) (hz : ∀ᵐ ω ∂μ, δ ≤ z ω)
    (hw : Measurable w) (hb : ∀ y, |w y| ≤ W) (hmz : Measurable z)
    (hu : Measurable (Function.uncurry u)) (h2 : ∀ᵐ ω ∂μ, MemLp (u ω) 2 volume)
    (hclock : Integrable (fun ω => ∫ y, u ω y ^ 2) μ) (l : ℝ) :
    Tendsto (fun η => (-2*l) * ∫ ω, ∫ t, normalized a x (z ω) w (u ω) t *
      (∫ s, dilate φ η (t-s)*normalized a x (z ω) w (u ω) s) ∂volume ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 ((-2*l) * ∫ ω, ∫ t, normalized a x (z ω) w (u ω) t ^ 2 ∂volume ∂μ)) := by
  have := law_prob hc hk hn hi
  have h := normalized_stopped_limit (mollifierLaw φ) x ha hd hz hw hb hmz hu h2 hclock
  refine ((tendsto_const_nhds (x := -2*l)).mul (h.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have he : 0 < η := hη
  simp_rw [diag_dilate hc hn he]

include hc hk hn hi in
theorem smooth_limit {l : ℝ} (hl : 0 ≤ l) (x : ℝ) :
    Tendsto (fun η => smoothCusp l (dilate φ η) x) (𝓝[>] (0:ℝ)) (𝓝 (exp (-l*|x|))) := by
  have := law_prob hc hk hn hi
  let G := fun η r : ℝ => exp (-l*|x-η*r|)
  have ht : Tendsto (fun η => ∫ r, G η r ∂mollifierLaw φ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ _ : ℝ, exp (-l*|x|) ∂mollifierLaw φ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun η => (show Continuous (G η) by unfold G; fun_prop).aestronglyMeasurable)
      (.of_forall fun η => .of_forall fun r => ?_) (integrable_const _) ?_
    · rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (abs_nonneg _))
    · filter_upwards with r
      have h : Continuous (fun η => G η r) := by unfold G; fun_prop
      simpa only [G,zero_mul,sub_zero] using (h.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [integral_const,probReal_univ,one_smul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have he : 0 < η := hη
  have hd := dilate_integral hc hn he (fun r => exp (-l*|x-r|))
  unfold smoothCusp G
  rw [← hd]
  exact integral_congr_ae (.of_forall fun r => mul_comm _ _)

#print axioms stopped_cusp_diagonal
#print axioms smooth_limit
end Unified.Theory09

namespace Unified.Theory09

variable {φ : ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ r, 0 ≤ φ r) (hi : (∫ r, φ r) = 1)
    (hs : ∀ r, 1 ≤ |r| → φ r = 0)

include hc hk hn hi in
theorem dilate_data {η : ℝ} (he : 0 < η) :
    Continuous (dilate φ η) ∧ HasCompactSupport (dilate φ η) ∧
    (∀ t, 0 ≤ dilate φ η t) ∧ (∫ t, dilate φ η t) = 1 := by
  have := law_prob hc hk hn hi
  refine ⟨by unfold dilate; fun_prop, ?_, fun t => mul_nonneg (inv_nonneg.mpr he.le) (hn _), ?_⟩
  · exact (hk.comp_smul (inv_ne_zero he.ne')).mul_left (f := fun _ => η⁻¹)
  · simpa using dilate_integral hc hn he (fun _ => 1)

include hc hk hn hi in
theorem slope_bound {l : ℝ} (hl : 0 ≤ l) (x : ℝ) : |slope l φ x| ≤ l := by
  have hp : 0 ≤ leftPart l φ x :=
    mul_nonneg (exp_pos _).le (integral_nonneg fun y => mul_nonneg (exp_pos _).le (hn y))
  have hq : 0 ≤ rightPart l φ x :=
    mul_nonneg (exp_pos _).le (integral_nonneg fun y => mul_nonneg (exp_pos _).le (hn y))
  have hb := (le_abs_self _).trans (cusp_unit l hc hk hl hn hi x)
  rw [split_cusp l hc hk] at hb
  rw [slope,abs_mul,abs_of_nonneg hl]
  exact mul_le_of_le_one_right hl (abs_le.mpr ⟨by linarith,by linarith⟩)

include hc hk hn hi hs in
theorem slope_limit {l : ℝ} (hl : 0 ≤ l) (x : ℝ) :
    Tendsto (fun η => x*slope l (dilate φ η) x) (𝓝[>] (0:ℝ))
      (𝓝 ((-l*|x|)*exp (-l*|x|))) := by
  have ht := (smooth_limit hc hk hn hi hl x).const_mul (-l*|x|)
  refine ht.congr' ?_
  by_cases hx : x = 0
  · simp [hx]
  have hp : 0 < |x| := abs_pos.mpr hx
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with η hη ht'
  have he : 0 < η := hη
  have hsmall : η < |x| := ht'
  obtain ⟨h₁,h₂,_,_⟩ := dilate_data hc hk hn hi he
  have hz (y : ℝ) (hy : η ≤ |y|) : dilate φ η y = 0 := by
    have hb : 1 ≤ |η⁻¹*y| := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr he), ← div_eq_inv_mul, one_le_div he]
      exact hy
    rw [dilate,hs _ hb,mul_zero]
  rw [split_cusp l h₁ h₂,slope]
  rcases lt_or_gt_of_ne hx with h|h
  · rw [abs_of_neg h] at hsmall ⊢
    have hleft : leftPart l (dilate φ η) x = 0 := by
      unfold leftPart
      rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
      intro y hy
      change y < x at hy
      rw [hz y (by linarith [neg_le_abs y]),mul_zero]
    rw [hleft]
    ring
  · rw [abs_of_pos h] at hsmall ⊢
    have hright : rightPart l (dilate φ η) x = 0 := by
      unfold rightPart
      rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
      intro y hy
      change x ≤ y at hy
      rw [hz y (by linarith [le_abs_self y]),mul_zero]
    rw [hright]
    ring

include hc hk hn hi hs in
theorem stopped_slope_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : Ω → ℝ} (hr : Measurable r) (hri : Integrable r μ) {l : ℝ} (hl : 0 ≤ l) :
    Tendsto (fun η => ∫ ω, r ω*slope l (dilate φ η) (r ω) ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ ω, (-l*|r ω|)*exp (-l*|r ω|) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hri.abs.mul_const l)
    (.of_forall fun ω => slope_limit hc hk hn hi hs hl (r ω))
  · filter_upwards [self_mem_nhdsWithin] with η hη
    obtain ⟨h₁,h₂,_,_⟩ := dilate_data hc hk hn hi (show 0 < η from hη)
    have h : Continuous (slope l (dilate φ η)) := continuous_iff_continuousAt.mpr fun x =>
      (cusp_second l h₁ h₂ x).continuousAt
    exact (hr.mul (h.measurable.comp hr)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    obtain ⟨h₁,h₂,h₃,h₄⟩ := dilate_data hc hk hn hi (show 0 < η from hη)
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (slope_bound h₁ h₂ h₃ h₄ hl _) (abs_nonneg _)

#print axioms stopped_slope_limit
end Unified.Theory09
